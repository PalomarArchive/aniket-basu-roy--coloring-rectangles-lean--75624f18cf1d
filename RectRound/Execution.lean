module

public import RectRound.Fractional
public import RectRound.FiniteLP
public import RectRound.PhaseBits
public import RectRound.LPColor

@[expose] public section

/-!
# Complete traces for the rational LP method

Each nonempty residual set requires one feasible vector for the finite
system. Every trace carries the first-completion, palette and LP data.
The duration and cost guarantees will be derived for every trace.
-/
namespace RectRound.LP
open Finset PhaseBits ColoringRectangles.Compression
open scoped Classical
variable {n B : ℕ} {α : Type} [LinearOrder α] {R : Fin n → Rect α}
  {z : Fin n → ℚ}

def live (z : Fin n → ℚ) := univ.filter fun i => 0 < z i

structure Output (n : ℕ) where
  time : ℚ
  load : Fin n → ℚ
  d : ℕ
  sets : Fin d → Vertices n
  weights : Fin d → ℚ

structure Batch (R : Fin n → Rect α) (B : ℕ) (z : Fin n → ℚ) where
  step : Step B z
  feasible : FiniteRates R (live z) step.x
  d : ℕ
  S : Fin d → Vertices n
  a : Fin d → ℚ
  atoms : step.atom = List.ofFn a
  ind : ∀ k, Indep (points R) (S k)
  price : ∑ k, a k = 8
  service : ∀ v, (∑ k, if v ∈ S k then a k else 0) = step.x v

def Batch.output (b : Batch R B z) : Output n :=
  ⟨b.step.δ,fun i => b.step.δ * b.step.x i,b.d,b.S,fun k => b.step.δ * b.a k⟩

theorem Batch.shrinks (b : Batch R B z) : live b.step.next ⊂ live z := by
  have le (i) : b.step.next i ≤ z i :=
    sub_le_self _ (mul_nonneg b.step.duration.le (b.feasible.nn i))
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (le i)⟩,?_⟩
  intro h
  have hp : 0 < z b.step.b := b.step.finish ▸ mul_pos b.step.duration b.step.positive
  have bad := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hp⟩))).2
  simp [Step.next,b.step.finish] at bad

theorem Batch.atom (b : Batch R B z) (k : Fin b.d) :
    Grid b.step.D (b.a k) ∧ b.a k ≤ 8 :=
  b.step.weights _ (by rw [b.atoms]; exact List.mem_ofFn.mpr ⟨k,rfl⟩)

theorem Batch.recorded (b : Batch R B z) (k : Fin b.output.d) :
    b.output.weights k ∈ b.step.record := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b.a k,?_,rfl⟩)
  rw [b.atoms]
  exact List.mem_ofFn.mpr ⟨k,rfl⟩

inductive Execution (R : Fin n → Rect α) (B : ℕ) : (Fin n → ℚ) → List (Output n) → Prop where
  | done {z : Fin n → ℚ} (h : ∀ i, z i = 0) : Execution R B z []
  | more {z : Fin n → ℚ} {l : List (Output n)} (b : Batch R B z) (next : Execution R B b.step.next l) :
      Execution R B z (b.output :: l)

variable {l : List (Output n)}

theorem Execution.records (h : Execution R B z l) {k : ℕ} {out : List ℚ}
    (pre : Prefix n B k z out) :
    ∃ out', Prefix n B (k+l.length) (fun _ => 0) out' ∧
      (∀ y ∈ out, y ∈ out') ∧ ∀ i : Fin l.length, ∀ j, (l.get i).weights j ∈ out' := by
  induction h generalizing k out with
  | @done z h =>
    have eq : z = fun _ => 0 := funext h
    subst z
    exact ⟨out,pre,fun _ h => h,fun i => Fin.elim0 i⟩
  | more b _ ih =>
    obtain ⟨out',post,sub,mem⟩ := ih (pre.step b.step)
    refine ⟨out',by simpa [Nat.add_assoc,Nat.add_comm 1] using post,
      fun _ h => sub _ (List.mem_append_right _ h),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun j => sub _ (List.mem_append_left _ (b.recorded j))
    | succ i => exact mem i

/-- A prescribed LP output on a bounded grid can always be used.
This is uniform over choices of the optimum basis or ties. -/
theorem next_batch (zn : ∀ i, 0 ≤ z i) (ne : (live z).Nonempty)
    {w : Fin n → ℚ} (h : FiniteRates R (live z) w)
    {D : ℕ} (pos : 0 < D) (size : D ≤ 2^B) (grid : ∀ i, Grid D (w i)) :
    ∃ b : Batch R B z, b.step.x = w := by
  have f := h.feasible
  obtain ⟨d,S,a,num,ind,nn,ag,tot,svc⟩ := f.colored_grid grid
  obtain ⟨δ,hδ,fits,b,_,wb,eq⟩ := Phase.until_first zn (fun i => by simp [live]) ne h.nn
    (fun i h => minimal_sub _ _ (f.supp i h)) f.cover
  have good : ∀ v ∈ List.ofFn a, Grid D v ∧ v ≤ 8 := by
    intro v hv
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨ag k,(single_le_sum (fun i _ => nn i) (mem_univ k)).trans_eq tot⟩
  let s : Step B z := ⟨D,pos,size,w,grid,h.small,List.ofFn a,by simpa using num,
    good,δ,hδ,fits,b,wb,eq⟩
  exact ⟨⟨s,h,d,S,a,rfl,ind,tot,svc⟩,rfl⟩

/-- The bounded-size LP subproblem required at each step. -/
def Solvable (R : Fin n → Rect α) (B : ℕ) : Prop :=
  ∀ U : Vertices n, ∃ w D, FiniteRates R U w ∧ 0 < D ∧ D ≤ 2^B ∧ ∀ i, Grid D (w i)

theorem finish {z : Fin n → ℚ} (h : Solvable R B) (zn : ∀ i, 0 ≤ z i) :
    ∃ l, Execution R B z l := by
  by_cases ne : (live z).Nonempty
  · obtain ⟨_,_,valid,pos,size,grid⟩ := h (live z)
    obtain ⟨b,_⟩ := next_batch zn ne valid pos size grid
    have lt := card_lt_card b.shrinks
    obtain ⟨l,done⟩ := finish (z := b.step.next) h (fun i => sub_nonneg.mpr (b.step.served i))
    exact ⟨_,.more b done⟩
  · refine ⟨[],.done fun i => le_antisymm (le_of_not_gt ?_) (zn i)⟩
    exact fun hi => ne ⟨i,by simp [live,hi]⟩
termination_by (live z).card

def Valid (R : Fin n → Rect α) (o : Output n) :=
  o.d ≤ n + 1 ∧ (∀ j, Indep (points R) (o.sets j)) ∧ (∀ j, 0 ≤ o.weights j) ∧
  (∑ j, o.weights j) = 8 * o.time ∧
  (∀ v, (∑ j, if v ∈ o.sets j then o.weights j else 0) = o.load v)

theorem Batch.valid (b : Batch R B z) : Valid R b.output := by
  refine ⟨?_,b.ind,fun j => mul_nonneg b.step.duration.le
    ((b.atom j).1.nonneg b.step.pos),?_,?_⟩
  · simpa [b.atoms,output] using b.step.count
  · change (∑ j : Fin b.d, b.step.δ * b.a j) = 8 * b.step.δ
    rw [← mul_sum, b.price, mul_comm]
  · intro v
    change (∑ j : Fin b.d, if v ∈ b.S j then b.step.δ * b.a j else 0) =
      b.step.δ * b.step.x v
    rw [← b.service v, mul_sum]
    simp only [mul_ite, mul_zero]

theorem Execution.spec (h : Execution R B z l) :
    (∀ i, 0 < (l.get i).time) ∧ (∀ i v, 0 ≤ (l.get i).load v) ∧
    (∀ v, ∑ i, (l.get i).load v = z v) ∧ (∀ i, ∃ v, 0 < (l.get i).load v) ∧
    (∀ i j, i ≤ j → ∀ v, 0 < (l.get j).load v → ∀ y,
      (R v).bottom ≤ y ∧ y ≤ (R v).top →
      (l.get i).time ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y)
        then (l.get i).load u else 0) ∧
    (∀ i, Valid R (l.get i)) := by
  induction h with
  | done h =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun v => by simp [h],
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @more z l b _ ih =>
    obtain ⟨dp,nn,serve,used,cov,valid⟩ := ih
    have f := b.feasible.feasible
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact b.step.duration
      | succ i => exact dp i
    · intro i
      cases i using Fin.cases with
      | zero => exact fun j => mul_nonneg b.step.duration.le (f.nn j)
      | succ i => exact nn i
    · intro v
      change (∑ i : Fin (l.length+1), ((b.output :: l).get i).load v) = _
      rw [Fin.sum_univ_succ]
      change b.step.δ * b.step.x v + (∑ i, (l.get i).load v) = _
      rw [serve,Step.next,add_sub_cancel]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨_,mul_pos b.step.duration b.step.positive⟩
      | succ i => exact used i
    · intro i j hij v hv y hy
      cases i using Fin.cases with
      | zero =>
        apply Phase.scaled_cover f.cover b.step.duration _ y hy
        cases j using Fin.cases with
        | zero =>
          exact minimal_sub R _ (f.supp v (pos_of_mul_pos_right hv b.step.duration.le))
        | succ j =>
          apply b.shrinks.1
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          rw [← serve]
          exact lt_of_lt_of_le hv (single_le_sum (fun i _ => nn i v) (mem_univ j))
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge hij (Fin.succ_pos i)).elim
        | succ j => exact cov i j (Fin.succ_le_succ_iff.mp hij) v hv y hy
    · intro i
      cases i using Fin.cases with
      | zero => exact b.valid
      | succ i => exact valid i

/-- Output-size contract. All class weights share one denominator, with
a uniform bit bound derived from the per-phase LP bound. -/
def SmallWeights (B : ℕ) (C : RationalColoring R) :=
  ∃ Q : ℕ, 0 < Q ∧ Q < 2^(n*B+1) ∧ ∀ j, ∃ a : ℕ,
    a < 2^((n+1)*B+4) ∧ (a : ℚ) = Q * C.wt j

/-- Verification of every completed execution. The coloring weights are
exactly the scaled weights from the recorded phases. -/
theorem Execution.guarantee (h : Execution R B (fun _ => 1) l) :
    l.length ≤ n ∧
    ∃ C : RationalColoring R, C.d ≤ l.length * (n+1) ∧
      (C.cost : ℝ) ≤ K * (depth (points R) univ : ℝ) ∧ SmallWeights B C := by
  obtain ⟨out,post,_,mem⟩ := h.records Prefix.initial
  obtain ⟨len,_,Q,hq,small,_,bits⟩ := encoding post
  obtain ⟨hd,hn,total,used,cover,valid⟩ := h.spec
  let Δ := fun i => (l.get i).time
  have ht := duration_bound R Δ (fun i => (l.get i).load)
    hd hn (fun v => (total v).le) used cover
  let J := Σ i : Fin l.length, Fin (l.get i).d
  let e := (Fintype.equivFin J).symm
  let W : J → ℚ := fun j => (l.get j.1).weights j.2
  let A : J → Vertices n := fun j => (l.get j.1).sets j.2
  have svc (v : Fin n) : (∑ i, if v ∈ A (e i) then W (e i) else 0) = 1 := by
    rw [e.sum_comp (fun j => if v ∈ A j then W j else 0),Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => (valid i).2.2.2.2 v).trans (total v)
  let C : RationalColoring R := ⟨Fintype.card J,A ∘ e,W ∘ e,
    fun i => (valid (e i).1).2.1 _,fun i => (valid (e i).1).2.2.1 _,svc⟩
  refine ⟨by simpa using len,C,?_,?_,Q,hq,small,fun j => bits _ (mem (e j).1 (e j).2)⟩
  · change Fintype.card (Σ i : Fin l.length, Fin (l.get i).d) ≤ _
    rw [Fintype.card_sigma]
    calc _ ≤ ∑ _i : Fin l.length, (n+1) := sum_le_sum fun i _ => by simpa using (valid i).1
         _ = l.length * (n+1) := by simp
  · have cost : C.cost = 8 * ∑ i, Δ i := by
      change (∑ i, W (e i)) = _
      rw [e.sum_comp W,Fintype.sum_sigma,mul_sum]
      exact sum_congr rfl fun i _ => (valid i).2.2.2.1
    rw [cost,Rat.cast_mul,Rat.cast_ofNat,K,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem of_solvable (h : Solvable R B) :
    ∃ C : RationalColoring R, C.d ≤ n * (n+1) ∧
      (C.cost : ℝ) ≤ K * (depth (points R) univ : ℝ) ∧ SmallWeights B C := by
  obtain ⟨_,run⟩ := finish h (fun _ => zero_le_one)
  obtain ⟨len,C,count,cost,small⟩ := run.guarantee
  exact ⟨C,count.trans (Nat.mul_le_mul_right _ len),cost,small⟩

end RectRound.LP
