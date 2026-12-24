module

public import RectRound.PhaseBits
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# A common denominator from an integer basis

The absolute determinant of an invertible square integer matrix clears
all coordinates of a nonnegative solution with integral right-hand side.
For entries of absolute value at most one the Leibniz formula bounds
this denominator by n!, hence by 2^(n*n). The empty basis is allowed.
-/

namespace RectRound.PhaseBits
open Matrix Finset

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

theorem det_factorial (small : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs ≤ n.factorial := by
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (1 : ℤ) := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,abs_prod]
      have h : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rw [← Int.natCast_natAbs,Int.units_natAbs,Nat.cast_one]
      simp only [Int.cast_id,h,one_mul]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => small (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

theorem det_bits (small : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs ≤ 2^(n*n) := by
  rw [pow_mul]
  exact (det_factorial A small).trans ((Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n))

variable (b : Fin n → ℤ) (w : Fin n → ℚ)

/-- The integral adjugate gives the numerator before taking absolute values. -/
theorem adjugate_numerator
    (hw : (A.map (Int.cast : ℤ → ℚ)).mulVec w = fun i => (b i : ℚ)) (i : Fin n) :
    ((A.adjugate.mulVec b i : ℤ) : ℚ) = (A.det : ℚ) * w i := by
  let f := Int.castRingHom ℚ
  change (f.mapMatrix A).mulVec w = f ∘ b at hw
  have he := f.map_mulVec A.adjugate b i
  change f (A.adjugate.mulVec b i) = ((f.mapMatrix A.adjugate).mulVec (f ∘ b)) i at he
  rw [← hw,f.map_adjugate,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,← f.map_det] at he
  exact he

theorem basic_grid (small : ∀ i j, |A i j| ≤ 1) (hd : A.det ≠ 0)
    (hw : (A.map (Int.cast : ℤ → ℚ)).mulVec w = fun i => (b i : ℚ)) (nn : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(n*n) ∧ ∀ i, Grid D (w i) := by
  refine ⟨A.det.natAbs,Int.natAbs_pos.mpr hd,det_bits A small,?_⟩
  intro i
  refine ⟨(A.adjugate.mulVec b i).natAbs,?_⟩
  rw [Nat.cast_natAbs,Int.cast_abs,adjugate_numerator A b w hw i,abs_mul,
      abs_of_nonneg (nn i),Nat.cast_natAbs,Int.cast_abs]

theorem basic_grid_01 (small : ∀ i j, A i j = 0 ∨ A i j = 1) (hd : A.det ≠ 0)
    (hw : (A.map (Int.cast : ℤ → ℚ)).mulVec w = fun i => (b i : ℚ)) (nn : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(n*n) ∧ ∀ i, Grid D (w i) := by
  apply basic_grid A b w _ hd hw nn
  intro i j
  rcases small i j with h|h <;> simp [h]

end RectRound.PhaseBits
