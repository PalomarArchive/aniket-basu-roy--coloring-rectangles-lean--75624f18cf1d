module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The logarithmic potential in Section 6.1

The index type is the fixed nonempty collection of point cliques. A clique
may have residual size zero and then contributes one to the exponential sum.
The argument also works when there is a single clique.
-/

namespace RectRound

noncomputable section

variable {J : Type*} [Fintype J] {r : ℝ}

/-- Logarithm to base `r` of the mean of the exponential clique weights. -/
def pot (r : ℝ) (z : J → ℕ) : ℝ :=
  Real.log ((∑ j, r ^ z j) / (Fintype.card J : ℝ)) / Real.log r

variable [Nonempty J]

private theorem sumPowPos (hr : 1 < r) (z : J → ℕ) :
    0 < ∑ j, r ^ z j :=
  Finset.sum_pos (fun _ _ => pow_pos (zero_lt_one.trans hr) _) Finset.univ_nonempty

theorem pot_nonneg (hr : 1 < r) (z : J → ℕ) : 0 ≤ pot r z := by
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine div_nonneg (Real.log_nonneg ((one_le_div hm).mpr ?_)) (Real.log_pos hr).le
  calc
    (Fintype.card J : ℝ) = ∑ _j : J, (1 : ℝ) := by simp
    _ ≤ ∑ j, r ^ z j := Finset.sum_le_sum (fun _ _ => one_le_pow₀ hr.le)

theorem pot_le (hr : 1 < r) (z : J → ℕ) {w : ℕ} (hw : ∀ j, z j ≤ w) :
    pot r z ≤ (w : ℝ) := by
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [pot, div_le_iff₀ (Real.log_pos hr), ← Real.log_pow]
  apply Real.log_le_log (div_pos (sumPowPos hr z) hm)
  apply (div_le_iff₀ hm).mpr
  calc
    ∑ j, r ^ z j ≤ ∑ _j : J, r ^ w :=
      Finset.sum_le_sum (fun j _ => pow_le_pow_right₀ hr.le (hw j))
    _ = r ^ w * (Fintype.card J : ℝ) := by simp [mul_comm]

theorem le_pot_add (hr : 1 < r) (z : J → ℕ) (j : J) :
    (z j : ℝ) ≤ pot r z + Real.log (Fintype.card J : ℝ) / Real.log r := by
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [pot, ← add_div, Real.log_div (sumPowPos hr z).ne' hm.ne', sub_add_cancel,
    le_div_iff₀ (Real.log_pos hr), ← Real.log_pow]
  have ha : ∀ i, 0 < r ^ z i := fun _ => pow_pos (zero_lt_one.trans hr) _
  apply Real.log_le_log (ha j)
  exact Finset.single_le_sum (fun i _ => (ha i).le) (Finset.mem_univ j)

theorem pot_mono (hr : 1 < r) {y z : J → ℕ} (h : ∀ j, y j ≤ z j) :
    pot r y ≤ pot r z := by
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply div_le_div_of_nonneg_right _ (Real.log_pos hr).le
  apply Real.log_le_log (div_pos (sumPowPos hr y) hm)
  apply div_le_div_of_nonneg_right _ hm.le
  exact Finset.sum_le_sum (fun j _ => pow_le_pow_right₀ hr.le (h j))

/-- The tangent bound for the logarithm, with a positive scale factor. -/
private theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at h'
  linarith only [h']

/-- Entropy inequality, expressed as a lower bound on the weighted sum
of residual clique sizes. The tangent errors at the mean sum to zero. -/
theorem entropy (hr : 1 < r) (z : J → ℕ) :
    pot r z * (∑ j, r ^ z j) ≤ ∑ j, (z j : ℝ) * r ^ z j := by
  let Z := ∑ j, r ^ z j
  let b := Z / (Fintype.card J : ℝ)
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := div_pos (sumPowPos hr z) hm
  have ht : ∀ j, Real.log b * r ^ z j ≤
      Real.log r * ((z j : ℝ) * r ^ z j) + b - r ^ z j := by
    intro j
    have h := log_gap (pow_pos (zero_lt_one.trans hr) (z j)) hb
    rw [Real.log_pow] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
  have hmean : (∑ _j : J, b) = Z := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hmean] at hs
  change Real.log b * Z ≤ Real.log r * (∑ j, (z j : ℝ) * r ^ z j) + Z - Z at hs
  rw [add_sub_cancel_right] at hs
  rw [pot, div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos hr), mul_comm _ (Real.log r)]
  exact hs

omit [Nonempty J] in
/-- Exact loss of exponential mass when each clique is hit at most once. -/
theorem mass_loss (hr : 1 < r) (z y : J → ℕ)
    (hh : ∀ j, y j ≤ z j ∧ z j ≤ y j + 1) :
    (∑ j, r ^ z j) - (∑ j, r ^ y j) =
      (1 - 1 / r) * ∑ j, ((z j : ℝ) - (y j : ℝ)) * r ^ z j := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hj := hh j
  rcases (show z j = y j ∨ z j = y j + 1 by omega) with h | h
  · simp [h]
  · rw [h, Nat.cast_add, Nat.cast_one, pow_succ]
    have hr0 := (zero_lt_one.trans hr).ne'
    field_simp
    ring

/-- Section 6.1, one step. The heavy class condition counts the contribution
of a hit clique exactly once. No oracle identity is used in this inequality. -/
theorem decrease {r L : ℝ} (hr : 1 < r) (hl : 0 < L) (z y : J → ℕ)
    (hh : ∀ j, y j ≤ z j ∧ z j ≤ y j + 1)
    (hheavy : (∑ j, (z j : ℝ) * r ^ z j) ≤
      L * ∑ j, ((z j : ℝ) - (y j : ℝ)) * r ^ z j) :
    ((1 - 1/r) / Real.log r) * pot r z / L ≤ pot r z - pot r y := by
  let Z := ∑ j, r ^ z j
  let Y := ∑ j, r ^ y j
  let H := ∑ j, ((z j : ℝ) - (y j : ℝ)) * r ^ z j
  have hZ : 0 < Z := sumPowPos hr z
  have hY : 0 < Y := sumPowPos hr y
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ 1 - 1/r :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hr)).mpr hr.le)
  have hlog : (pot r z - pot r y) * Real.log r = Real.log Z - Real.log Y := by
    rw [pot, pot, ← sub_div, div_mul_cancel₀ _ (Real.log_pos hr).ne',
      Real.log_div hZ.ne' hm.ne', Real.log_div hY.ne' hm.ne']
    exact sub_sub_sub_cancel_right _ _ _
  rw [div_le_iff₀ hl, div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos hr)]
  apply (mul_le_mul_iff_of_pos_right hZ).mp
  calc
    (1 - 1 / r) * pot r z * Z = (1 - 1 / r) * (pot r z * Z) := mul_assoc _ _ _
    _ ≤ (1 - 1 / r) * (L * H) :=
      mul_le_mul_of_nonneg_left ((entropy hr z).trans hheavy) hd
    _ = L * (Z - Y) := by rw [mass_loss hr z y hh]; ring
    _ ≤ L * (Z * (Real.log Z - Real.log Y)) := mul_le_mul_of_nonneg_left (log_gap hZ hY) hl.le
    _ = (pot r z - pot r y) * L * Real.log r * Z := by rw [← hlog]; ring

end

end RectRound
