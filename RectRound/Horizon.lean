module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-horizon rounding for Corollary 5

The time-dependent base gives a telescoping inequality, with no logarithmic
or asymptotic estimates needed at any individual step. Time is indexed
forwards and residual sizes may be kept at zero if the trial ends early.
-/

namespace RectRound

noncomputable section

variable {J : Type*} [Fintype J] {a L β : ℝ}

/-- Bernoulli's estimate in a form that covers the empty clique too. -/
private theorem horizon_tangent (ha : 1 ≤ a) (hl : 1 ≤ L) (n : ℕ) :
    a ^ n - (a-1)/L * ((n : ℝ) * a ^ (n-1)) ≤ (a - (a-1)/L) ^ n := by
  have hd : 0 ≤ (a-1)/L := div_nonneg (sub_nonneg.mpr ha) (zero_le_one.trans hl)
  have hda : (a-1)/L ≤ a-1 := div_le_self (sub_nonneg.mpr ha) hl
  have hb : 0 ≤ a - (a-1)/L := by linarith only [hda]
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le a (a - (a-1)/L) n)
  rw [sub_sub_cancel, abs_of_nonneg hd, abs_of_nonneg (zero_le_one.trans ha),
    abs_of_nonneg hb, max_eq_left (sub_le_self _ hd), mul_assoc] at h
  linarith only [h]

/-- The same one-hit model as in Section 6.1, now weighted by
`a ^ (z - 1)`. For an empty clique the multiplicity is zero. -/
theorem horizon_step (ha : 1 ≤ a) (hl : 1 ≤ L) (z y : J → ℕ)
    (hh : ∀ j, y j ≤ z j ∧ z j ≤ y j + 1)
    (hheavy : (∑ j, (z j : ℝ) * a ^ (z j - 1)) ≤
      L * ∑ j, ((z j : ℝ) - (y j : ℝ)) * a ^ (z j - 1)) :
    (∑ j, a ^ y j) ≤ ∑ j, (a - (a-1)/L) ^ z j := by
  have hl0 := zero_lt_one.trans_le hl
  have hd : 0 ≤ (a-1)/L := div_nonneg (sub_nonneg.mpr ha) hl0.le
  have hsum := mul_le_mul_of_nonneg_left hheavy hd
  rw [← mul_assoc, div_mul_cancel₀ _ hl0.ne'] at hsum
  have hloss : (∑ j, a ^ z j) - (∑ j, a ^ y j) =
      (a-1) * ∑ j, ((z j : ℝ) - (y j : ℝ)) * a ^ (z j - 1) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hj := hh j
    rcases (show z j = y j ∨ z j = y j + 1 by omega) with h | h
    · simp [h]
    · rw [h, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  rw [← hloss] at hsum
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => horizon_tangent ha hl (z j))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith only [hsum, ht]

/-- Base with `s` steps still to be taken. -/
def horizon (β L : ℝ) (s : ℕ) : ℝ := 1 + β * (1 - 1/L)^s

theorem horizon_one (hb : 0 ≤ β) (hl : 1 ≤ L) (s : ℕ) :
    1 ≤ horizon β L s := by
  have hq : 0 ≤ 1 - 1/L := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hl)).mpr hl)
  exact le_add_of_nonneg_right (mul_nonneg hb (pow_nonneg hq _))

theorem horizon_succ (β L : ℝ) (s : ℕ) :
    horizon β L s - (horizon β L s - 1) / L = horizon β L (s+1) := by
  unfold horizon
  rw [pow_succ]
  ring

/-- The potential at the end of the trial bounds each final clique.
All hypotheses on the run are pointwise at time zero or local to a step. -/
theorem horizon_bound (hb : 0 ≤ β) (hl : 1 ≤ L) (t ω : ℕ) (z : ℕ → J → ℕ)
    (hz : ∀ j, z 0 j ≤ ω)
    (hh : ∀ i, i < t → ∀ j, z (i+1) j ≤ z i j ∧ z i j ≤ z (i+1) j + 1)
    (hheavy : ∀ i, i < t → let a := horizon β L (t - i - 1)
      (∑ j, (z i j : ℝ) * a ^ (z i j - 1)) ≤
        L * ∑ j, ((z i j : ℝ) - (z (i+1) j : ℝ)) * a ^ (z i j - 1))
    (j : J) :
    (1+β) ^ z t j ≤ (Fintype.card J : ℝ) * (1 + β * (1 - 1/L)^t)^ω := by
  let Φ : ℕ → ℝ := fun i => ∑ k, horizon β L (t-i) ^ z i k
  have step : ∀ i, i < t → Φ (i+1) ≤ Φ i := by
    intro i hi
    have h := horizon_step (horizon_one hb hl (t - i - 1)) hl
      (z i) (z (i+1)) (hh i hi) (hheavy i hi)
    simp only [horizon_succ, show t-i-1+1=t-i by omega] at h
    dsimp only [Φ]
    rw [show t-(i+1)=t-i-1 by omega]
    exact h
  have chain : ∀ i, i ≤ t → Φ i ≤ Φ 0 := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (step i hi).trans (ih (Nat.le_of_succ_le hi))
  calc
    (1+β) ^ z t j ≤ Φ t := by
      dsimp only [Φ]
      simp only [Nat.sub_self, horizon, pow_zero, mul_one]
      have hp : 0 ≤ 1+β := add_nonneg zero_le_one hb
      exact Finset.single_le_sum (f := fun k => (1+β) ^ z t k)
        (fun _ _ => pow_nonneg hp _) (Finset.mem_univ j)
    _ ≤ Φ 0 := chain t le_rfl
    _ ≤ ∑ _k : J, horizon β L t ^ ω := by
      dsimp only [Φ, Nat.sub_zero]
      exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (horizon_one hb hl t) (hz k))
    _ = (Fintype.card J : ℝ) * (1 + β * (1 - 1/L)^t)^ω := by simp [horizon]

end

end RectRound
