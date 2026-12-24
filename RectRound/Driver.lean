module

public import RectRound.Control

@[expose] public section

/-!
# Deterministic fractional coloring relative to a rational LP routine

The input callback is untrusted. Wrong answers can stop the run, but every
successful result has the claimed independent sets, weights and size. The
driver always succeeds for a callback meeting the basic solution contract.
-/
namespace RectRound.LP
open Finset PhaseBits ColoringRectangles.Compression
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

/-- Pick the least index achieving the first-completion time. -/
def makeBatch : Builder R := by
  intro z zn ne a ok
  have h := (Vertex.rows_iff R (live z) a.w).mp ok.1
  have f := h.feasible
  let p := f.compute ok.2.2.2
  let T := candidates z a.w
  have tn : T.Nonempty := eligible zn ne h
  let b := T.min' tn
  have hb : b ∈ T := T.min'_mem tn
  have wb : 0 < a.w b := (mem_filter.mp hb).2.1
  have zb := (mem_filter.mp (minimal_sub R _ (f.supp b wb))).2
  have good : ∀ v ∈ List.ofFn p.a, Grid a.D v ∧ v ≤ 8 := by
    intro v hv
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨p.ag k,(single_le_sum (fun i _ => p.nn i) (mem_univ k)).trans_eq p.tot⟩
  let s : Step (n*n) z := ⟨a.D,ok.2.1,ok.2.2.1,a.w,ok.2.2.2,h.small,
    List.ofFn p.a,by simpa using p.num,good,z b / a.w b,div_pos zb wb,
    (mem_filter.mp hb).2.2,b,wb,div_mul_cancel₀ _ wb.ne'⟩
  exact ⟨s,h,p.d,p.S,p.a,rfl,p.ind,p.tot,p.svc⟩

/-- Uses at most n sequential calls to the solver. -/
def run (solve : Solver n) : Option (List (Output n)) :=
  loop (makeBatch R) solve n (fun _ => 1) (fun _ => zero_le_one)

variable {R} {solve : Solver n}

theorem run_valid {l} (h : run R solve = some l) :
    Execution R (n*n) (fun _ => 1) l :=
  sound (makeBatch R) solve n (fun _ => zero_le_one) h

theorem run_success (h : Reliable R solve) : ∃ l, run R solve = some l :=
  terminates (makeBatch R) solve h n (fun _ => zero_le_one) (by
    simpa using (live (fun _ : Fin n => (1:ℚ))).card_le_univ)

theorem run_guarantee {l} (h : run R solve = some l) :
    l.length ≤ n ∧
    ∃ C : RationalColoring R, C.d ≤ l.length * (n+1) ∧
      (C.cost : ℝ) ≤ K * (depth (points R) univ : ℝ) ∧ SmallWeights (n*n) C :=
  (run_valid h).guarantee

/-- The output itself, before any reindexing. -/
theorem actual_classes {l} (h : run R solve = some l) :
    (∀ i, Valid R (l.get i)) ∧
    (∀ v, (∑ i, ∑ j, if v ∈ (l.get i).sets j then (l.get i).weights j else 0) = 1) ∧
    ((∑ i, ∑ j, (l.get i).weights j : ℚ) : ℝ) ≤ K * (cliqueNumber R : ℝ) ∧
    ∃ Q : ℕ, 0 < Q ∧ Q < 2^(n*(n*n)+1) ∧ ∀ i j, ∃ a : ℕ,
      a < 2^((n+1)*(n*n)+4) ∧ (a : ℚ) = Q * (l.get i).weights j := by
  have r := run_valid h
  obtain ⟨hd,hn,tot,used,cov,valid⟩ := r.spec
  refine ⟨valid,fun v => ?_,?_,?_⟩
  · exact (sum_congr rfl fun i _ => (valid i).2.2.2.2 v).trans (tot v)
  · have ht := duration_bound R (fun i => (l.get i).time) (fun i => (l.get i).load)
      hd hn (fun v => (tot v).le) used cov
    have eq : (∑ i, ∑ j, (l.get i).weights j) = 8 * ∑ i, (l.get i).time := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => (valid i).2.2.2.1
    rw [eq,Rat.cast_mul,Rat.cast_ofNat,clique_eq_depth,K,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · obtain ⟨out,post,_,mem⟩ := r.records Prefix.initial
    obtain ⟨_,_,Q,hq,small,_,bits⟩ := encoding post
    exact ⟨Q,hq,small,fun i j => bits _ (mem i j)⟩

end RectRound.LP
