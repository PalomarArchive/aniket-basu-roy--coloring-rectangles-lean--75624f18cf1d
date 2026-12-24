module

public import RectRound.Duration
public import RectRound.ExactRates
public import RectRound.EndToEnd

@[expose] public section

/-!
# Theorem 1 and its consequences for Section 6

The phase weights are rational. The sum type of per-phase palettes is
reindexed by an initial segment of the natural numbers. Exact service
and support size are proved before passing to a real-valued infimum.
-/
namespace RectRound
open Finset ColoringRectangles.Compression
noncomputable section
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

structure RationalColoring where
  d : ℕ
  set : Fin d → Vertices n
  wt : Fin d → ℚ
  ind : ∀ i, Indep (points R) (set i)
  nn : ∀ i, 0 ≤ wt i
  exact_service : ∀ v, (∑ i, if v ∈ set i then wt i else 0) = 1

namespace RationalColoring
variable {R} (C : RationalColoring R)

def cost : ℚ := ∑ i, C.wt i

def realCover : Cover (points R) univ where
  d := C.d
  set := C.set
  wt i := C.wt i
  sub _ := subset_univ _
  ind := C.ind
  nn i := by exact_mod_cast C.nn i
  covers v _ := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (C.exact_service v)
    simp only [Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one] at h
    exact h.ge

theorem upper : chiF R ≤ (C.cost : ℝ) := by
  have b : BddBelow (Set.range fun c : Cover (points R) univ => c.cost) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c,rfl⟩
    exact sum_nonneg fun i _ => c.nn i
  have h := csInf_le b (Set.mem_range_self (f := fun c : Cover (points R) univ => c.cost)
    C.realCover)
  unfold cost
  rw [Rat.cast_sum]
  exact h

end RationalColoring

theorem schedule_coloring {c : ℚ} (hc : 0 ≤ c) (hr : Phase.Oracle R c) :
    ∃ C : RationalColoring R, C.d ≤ n * (n+1) ∧
      (C.cost : ℝ) ≤ (c:ℝ) * gamma * (depth (points R) univ : ℝ) := by
  obtain ⟨p,Δ,L,small,hd,hn,total,used,cover,col⟩ := Phase.schedule hr
  have ht := duration_bound R Δ L hd hn (fun v => (total v).le) used cover
  unfold Phase.Colored at col
  choose d S w num ind nn price served using col
  let J := Σ i : Fin p, Fin (d i)
  let e := (Fintype.equivFin J).symm
  let W : J → ℚ := fun j => w j.1 j.2
  let A : J → Vertices n := fun j => S j.1 j.2
  have svc (v : Fin n) : (∑ i, if v ∈ A (e i) then W (e i) else 0) = 1 := by
    rw [e.sum_comp (fun j => if v ∈ A j then W j else 0),Fintype.sum_sigma]
    simp only [A,W,served,total]
  let C : RationalColoring R := ⟨Fintype.card J,A ∘ e,W ∘ e,
    fun i => ind _ _,fun i => nn _ _,svc⟩
  refine ⟨C,?_,?_⟩
  · change Fintype.card (Σ i : Fin p, Fin (d i)) ≤ _
    rw [Fintype.card_sigma]
    calc _ ≤ ∑ _i : Fin p, (n+1) := sum_le_sum fun i _ => by simpa using num i
         _ = p * (n+1) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ small
  · have cost : C.cost = c * ∑ i, Δ i := by
      change (∑ i, W (e i)) = _
      rw [e.sum_comp W,Fintype.sum_sigma,mul_sum]
      exact sum_congr rfl fun i _ => price i
    rw [cost,Rat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by exact_mod_cast hc)

/-- A stronger support assertion at the existential constant. No time
bound on finding the tight rates is used or asserted. -/
theorem theorem1_rational :
    ∃ C : RationalColoring R, C.d ≤ n * (n+1) ∧
      (C.cost : ℝ) ≤ 6 * gamma * (depth (points R) univ : ℝ) := by
  simpa using schedule_coloring R (by norm_num : (0:ℚ) ≤ 6) (Phase.tight_oracle R (ready R))

/-- Theorem 1, numerical inequality, also valid for the empty family. -/
theorem theorem1 : chiF R ≤ 6 * gamma * (depth (points R) univ : ℝ) := by
  obtain ⟨C,_,h⟩ := theorem1_rational R
  exact C.upper.trans h

theorem fractionalBound (α : Type) [LinearOrder α] : FractionalBound α :=
  fun S => theorem1 S

theorem theorem3_exists (α : Type) [LinearOrder α]
    {ρ ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m : ℕ} [NeZero m] (S : Fin m → Rect α),
      ∃ k : ℕ, Proper S k ∧ (k:ℝ) ≤
        (ρ * (1 + Real.log (K/ρ)) + ε) * chiF S + B * Real.log (2*m) :=
  theorem3_of_fractional (fractionalBound α) hρ hK hε

theorem corollary4_exists (α : Type) [LinearOrder α] {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m : ℕ} [NeZero m] (S : Fin m → Rect α),
      ∃ k : ℕ, Proper S k ∧ (k:ℝ) ≤
        (2 + 2 * Real.log (4*gamma) + ε) * chiF S + B * Real.log (2*m) :=
  corollary4_of_fractional (fractionalBound α) hε

end
end RectRound
