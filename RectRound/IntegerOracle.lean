module

public import RectRound.Oracle

@[expose] public section

/-!
# Integer objectives suffice for the packing calls

The conversion uses a single positive product of denominators. An explicit
size bound controls both the scaling factor and the resulting weights.
The interface `Packing` stores weights as reals. The transfer theorem for
a concrete rational vector identifies its output without real arithmetic.
A second reduction allows the underlying oracle to operate on the full
vertex set, even when the current residual set is empty.
-/

namespace RectRound
open Finset
variable {n : ℕ} {J : Type} {C : J → Vertices n} {ρ : ℝ}

/-- Natural-weight packing on a specified residual set. -/
structure NatPacking (C : J → Vertices n) (ρ : ℝ) where
  pick : Vertices n → (Fin n → ℕ) → Vertices n
  spec : ∀ U w, pick U w ⊆ U ∧ Indep C (pick U w) ∧
    ∀ I ⊆ U, Indep C I →
      (∑ v ∈ I, (w v : ℝ)) ≤ ρ * ∑ v ∈ pick U w, (w v : ℝ)

/-- Natural-weight packing with no residual-set argument. -/
structure FullNatPacking (C : J → Vertices n) (ρ : ℝ) where
  pick : (Fin n → ℕ) → Vertices n
  spec : ∀ w, Indep C (pick w) ∧ ∀ I, Indep C I →
    (∑ v ∈ I, (w v : ℝ)) ≤ ρ * ∑ v ∈ pick w, (w v : ℝ)

/-- Zero the weights of excluded vertices, then discard such vertices
from the answer. This does not require a tie-breaking convention. -/
def FullNatPacking.restrict (O : FullNatPacking C ρ) : NatPacking C ρ where
  pick U w := (O.pick (fun v => if v ∈ U then w v else 0)) ∩ U
  spec := by
    intro U w
    let w' := fun v => if v ∈ U then w v else 0
    have eq (I : Vertices n) :
        (∑ v ∈ I, (w' v : ℝ)) = ∑ v ∈ I ∩ U, (w v : ℝ) := by
      simp only [w', Nat.cast_ite, Nat.cast_zero, sum_ite_mem]
    obtain ⟨ha,hb⟩ := O.spec w'
    refine ⟨inter_subset_right, indep_mono C ha inter_subset_left, ?_⟩
    intro I sub ind
    have h := hb I ind
    rw [eq, inter_eq_left.mpr sub, eq] at h
    exact h

/-- Common positive scale, with empty product equal to one. -/
def denominatorScale (q : Fin n → ℚ) : ℕ := ∏ v, (q v).den

/-- Integer weights for a nonnegative rational objective. -/
def integerWeights (q : Fin n → ℚ) (v : Fin n) : ℕ :=
  (q v).num.natAbs * ∏ j ∈ univ.erase v, (q j).den

theorem denominatorScale_pos (q : Fin n → ℚ) : 0 < denominatorScale q :=
  prod_pos fun v _ => (q v).den_pos

theorem integerWeights_eq {q : Fin n → ℚ} (hn : ∀ v, 0 ≤ q v) (v : Fin n) :
    (integerWeights q v : ℝ) = (denominatorScale q : ℝ) * (q v : ℝ) := by
  have hd : (0 : ℝ) < (q v).den := Nat.cast_pos.mpr (q v).den_pos
  have hnum : ((q v).num.natAbs : ℝ) = ((q v).num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn v))]
  unfold denominatorScale integerWeights
  rw [← mul_prod_erase univ (fun i => (q i).den) (mem_univ v), Nat.cast_mul,
    Nat.cast_mul, hnum, Rat.cast_def]
  rw [mul_comm (↑(q v).den : ℝ), mul_assoc, mul_div_cancel₀ _ hd.ne', mul_comm]

/-- The output integers are bounded by `2^(b*n)` when each input numerator
and denominator is bounded by `2^b`. In particular the representation uses
at most `b*n+1` bits per integer, including the all-zero case. -/
theorem integerWeights_size (q : Fin n → ℚ) (b : ℕ)
    (hn : ∀ v, (q v).num.natAbs ≤ 2^b) (hd : ∀ v, (q v).den ≤ 2^b) :
    denominatorScale q ≤ 2^(b*n) ∧ ∀ v, integerWeights q v ≤ 2^(b*n) := by
  have prodBound (f : Fin n → ℕ) (hf : ∀ i, f i ≤ 2^b) :
      (∏ i, f i) ≤ 2^(b*n) := by
    calc
      ∏ i, f i ≤ ∏ _i : Fin n, (2:ℕ)^b := prod_le_prod' fun i _ => hf i
      _ = 2^(b*n) := by rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
  refine ⟨prodBound (fun v => (q v).den) hd, ?_⟩
  intro v
  let f := fun i => if i = v then (q v).num.natAbs else (q i).den
  have hf (i) : f i ≤ 2^b := by
    by_cases h : i = v
    · simpa only [f, if_pos h] using hn v
    · simpa only [f, if_neg h] using hd i
  have e : integerWeights q v = ∏ i, f i := by
    rw [← mul_prod_erase univ f (mem_univ v), show f v = (q v).num.natAbs by simp [f]]
    apply congrArg ((q v).num.natAbs * ·)
    exact prod_congr rfl fun i hi => (if_neg (mem_erase.mp hi).1).symm
  rw [e]
  exact prodBound f hf

/-- Clearing denominators commutes with the objective on every subfamily. -/
theorem scaled_mass {q : Fin n → ℚ} (hn : ∀ v, 0 ≤ q v) (I : Vertices n) :
    (∑ v ∈ I, (integerWeights q v : ℝ)) = (denominatorScale q : ℝ) * mass (fun v => q v) I := by
  simp only [integerWeights_eq hn, mass, mul_sum]

/-- The ratio is unchanged by clearing denominators. -/
theorem NatPacking.rational_spec (O : NatPacking C ρ) (U : Vertices n)
    {q : Fin n → ℚ} (hn : ∀ v, 0 ≤ q v) :
    let A := O.pick U (integerWeights q)
    A ⊆ U ∧ Indep C A ∧ ∀ I ⊆ U, Indep C I →
      mass (fun v => q v) I ≤ ρ * mass (fun v => q v) A := by
  obtain ⟨sub,ind,h⟩ := O.spec U (integerWeights q)
  refine ⟨sub,ind,fun I hi hind => ?_⟩
  have e := h I hi hind
  rw [scaled_mass hn, scaled_mass hn, mul_left_comm ρ] at e
  exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (denominatorScale_pos q) : (0:ℝ) < denominatorScale q)).mp e

noncomputable section
open Classical

/-- An inverse to the rational embedding on its image. Supplies an arbitrary
value off the image, where the packing interface has no obligations. -/
def readRat (x : ℝ) : ℚ :=
  if h : ∃ r : ℚ, (r:ℝ) = x then h.choose else 0

private theorem readRat_cast (q : ℚ) : readRat q = q := by
  have h : ∃ r : ℚ, (r:ℝ) = q := ⟨q,rfl⟩
  rw [readRat, dif_pos h]
  exact Rat.cast_injective (α := ℝ) h.choose_spec

/-- Convert the integer oracle to the contract used by both rounding methods. -/
def NatPacking.toPacking (O : NatPacking C ρ) : Packing C ρ where
  pick U u := O.pick U (integerWeights (fun v => readRat (u v)))
  spec := by
    intro U u hu
    choose q hq using fun v => (hu v).2
    have hn (v : Fin n) : 0 ≤ q v :=
      Rat.cast_nonneg (K := ℝ) |>.mp (by rw [hq]; exact (hu v).1)
    have eq : u = fun v => (q v : ℝ) := funext fun v => (hq v).symm
    rw [eq]
    simp only [readRat_cast]
    exact O.rational_spec U hn

/-- A caller with a rational vector can run the underlying integer routine
directly. No real-valued inverse is needed in this implementation. -/
theorem NatPacking.toPacking_pick (O : NatPacking C ρ) (U : Vertices n) (q : Fin n → ℚ) :
    O.toPacking.pick U (fun v => q v) = O.pick U (integerWeights q) := by
  simp only [NatPacking.toPacking, readRat_cast]

end
end RectRound
