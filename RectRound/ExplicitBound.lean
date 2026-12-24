module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit rounding constants for Corollary 5

The final potential inequality is turned into a color bound using natural
logarithms. Splitting the exponent at 38 log 2 keeps the remaining
arithmetic small. All bounds are exact.
-/

namespace RectRound

open Real

/-- The numerical exponential estimate used in Section 6.2. -/
theorem exp_ratio_lower : (280000000000 : ℝ) < exp (5300 / 201) := by
  have e : exp (38 * log 2) = (2 : ℝ) ^ 38 := by
    rw [show 38 * log 2 = log ((2 : ℝ) ^ 38) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  calc
    (280000000000 : ℝ) < 2 ^ 38 * (5300 / 201 - 38 * log 2 + 1) := by
      linarith only [Real.log_two_lt_d9]
    _ ≤ 2 ^ 38 * exp (5300 / 201 - 38 * log 2) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ = exp (5300 / 201) := by rw [← e, ← Real.exp_add, add_sub_cancel]

/-- The trial length cancels in the upper bound on the survival factor. -/
theorem survival_bound {t : ℕ} (ht : (53 : ℝ) ≤ t) :
    (1 - 1 / ((201 / 100 : ℝ) * (t / 53))) ^ t ≤ 1 / 280000000000 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have eq : 1 / ((201 / 100 : ℝ) * (t / 53)) = 5300 / 201 / t := by
    field_simp
    ring
  rw [eq]
  refine (Real.one_sub_div_pow_le_exp_neg (by linarith : (5300 : ℝ) / 201 ≤ t)).trans ?_
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 exp_ratio_lower.le

/-- The coefficients following the logarithm of the final potential bound. -/
theorem explicit_remainder {n w ω : ℕ} (hn : 4 ≤ n)
    (h : (w : ℝ) * (30 * log 2) ≤ 2 * log n + ω * (2 ^ 30 / 280000000000)) :
    1 + 9973 * (w : ℝ) < (184 / 100 : ℝ) * ω + 960 * log n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 2 * log 2 ≤ log n := by
    have e := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ n by linarith)
    rw [Real.log_pow] at e
    norm_num at e
    exact e
  have hlog : 1 < 73 / 100 * log n := by linarith only [Real.log_two_gt_d9, h4]
  have hcoef : 9973 * (w : ℝ) ≤ 184 / 100 * ω + 95927 / 100 * log n := by
    have low := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) w)
    linarith only [low, h, Nat.cast_nonneg (α := ℝ) ω, Real.log_natCast_nonneg n]
  linarith only [hlog, hcoef]

/-- For the trial with 53 X ≤ t ≤ 53 X + 1, the final potential estimate
implies the strict color bound. Here X is the fractional chromatic number,
ω is the initial depth, w the residual depth, and m counts point cliques. -/
theorem explicit_bound {n t w ω : ℕ} {m X : ℝ} (hn : 4 ≤ n)
    (hm : m ≤ (n : ℝ) ^ 2) (hX : 1 ≤ X) (hω : (ω : ℝ) ≤ X)
    (ht : 53 * X ≤ (t : ℝ)) (ht' : (t : ℝ) ≤ 53 * X + 1)
    (h : ((2 : ℝ) ^ 30) ^ w ≤
      m * (1 + ((2 : ℝ) ^ 30 - 1) * (1 - 1 / ((201 / 100 : ℝ) * (t / 53))) ^ t) ^ ω) :
    (t : ℝ) + 9973 * w < 55 * X + 960 * log n := by
  have nt : (53 : ℝ) ≤ t := by linarith only [hX, ht]
  have npos : 0 < n := by omega
  let q := 1 - 1 / ((201 / 100 : ℝ) * (t / 53))
  let b := 1 + ((2 : ℝ) ^ 30 - 1) * q ^ t
  have hq : 0 ≤ q := by
    apply sub_nonneg.2
    exact div_le_one_of_le₀ (by linarith only [nt]) (by linarith only [nt])
  have hb : 0 < b := by
    have hc : (0 : ℝ) < 2 ^ 30 - 1 := by norm_num
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (pow_nonneg hq _))
  have hlog : log b ≤ 2 ^ 30 / 280000000000 := by
    apply (Real.log_le_sub_one_of_pos hb).trans
    have hq' : q ^ t ≤ 1 / 280000000000 := survival_bound nt
    dsimp only [b]
    linarith only [hq']
  have hs : ((2 : ℝ) ^ 30) ^ w ≤ (n : ℝ) ^ 2 * b ^ ω :=
    h.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hb.le _))
  have hdepth := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at hdepth
  norm_num only [Nat.cast_ofNat] at hdepth
  have hk := explicit_remainder (w := w) (ω := ω) hn
    (hdepth.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ω)) _))
  linarith only [hk, hω, hX, ht']

end RectRound
