module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two phases of the rounding argument (Section 6.1)

Here `X` is the original fractional chromatic number. Time is indexed by
the number of extracted color classes. The hypotheses allow extension by zero
once the residual family is empty. No choice of a prefix by the algorithm
requires knowledge of `X`.
-/

namespace RectRound

/-- Multiplicative decrease for a nonnegative potential, including after it vanishes. -/
theorem exponentialPhase {X δ : ℝ} (P : ℕ → ℝ) (hinit : P 0 ≤ X)
    (hp : ∀ i, 0 ≤ P i) (hdrop : ∀ i, δ * P i ≤ P i - P (i+1))
    (s : ℕ) : P s ≤ X * Real.exp (-(s * δ)) := by
  induction s with
  | zero => simpa using hinit
  | succ s ih =>
    calc
      P (s + 1) ≤ P s * (-δ + 1) := by linarith only [hdrop s]
      _ ≤ P s * Real.exp (-δ) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hp s)
      _ ≤ X * Real.exp (-(s * δ)) * Real.exp (-δ) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = X * Real.exp (-(↑(s + 1) * δ)) := by
        rw [mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, neg_add]

/-- Starting at `a`, either the threshold has been reached or each of
the `b` steps gives the full additive decrease. -/
theorem additivePhase {T c : ℝ} (P : ℕ → ℝ) (hmono : ∀ i, P (i+1) ≤ P i)
    (hdrop : ∀ i, T < P i → c ≤ P i - P (i+1)) (a b : ℕ) :
    P (a+b) ≤ T ∨ P (a+b) + b * c ≤ P a := by
  induction b with
  | zero => right; simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.cast_succ]
    by_cases h : P (a+b) ≤ T
    · exact Or.inl ((hmono _).trans h)
    · right
      linarith only [ih.resolve_left h, hdrop (a+b) (lt_of_not_ge h)]

/-- The two ceiling bounds from Section 6.1. The witness is the sum of
the two ceilings. In the case `D = 0` it has zero residual depth. -/
theorem phases {ρ K X α D η : ℝ}
    (hρ : 2 < ρ) (hK : ρ < K) (hX : 1 ≤ X) (ha : 0 < α)
    (hD : 0 ≤ D) (he : 0 < η) (P w : ℕ → ℝ) (hinit : P 0 ≤ X)
    (hp : ∀ i, 0 ≤ P i) (hw : ∀ i, P i ≤ w i) (hw' : ∀ i, w i ≤ P i + D)
    (hstep : ∀ i, 0 < P i → α * P i / min (ρ * X) (K * w i) ≤ P i - P (i+1))
    (hmono : ∀ i, P (i+1) ≤ P i) :
    ∃ i : ℕ, (i : ℝ) ≤ ρ / α * (1 + Real.log (K/ρ) + η) * X + 2 ∧
      w i ≤ (1+1/η)*D := by
  have hr : 0 < ρ := by linarith
  have hk : 0 < K := hr.trans hK
  have hx : 0 < X := by linarith
  have hm (i : ℕ) (h : 0 < P i) : 0 < min (ρ * X) (K * w i) :=
    lt_min (mul_pos hr hx) (mul_pos hk (h.trans_le (hw i)))
  have hlog := Real.log_nonneg ((one_le_div hr).mpr hK.le)
  let A := ρ * X / α * Real.log (K/ρ)
  let B := (1+η) * ρ * X / α
  let a := ⌈A⌉₊
  let b := ⌈B⌉₊
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  -- Use the packing guarantee through the first ceiling.
  have hdrop₁ (i : ℕ) : α / (ρ*X) * P i ≤ P i - P (i+1) := by
    rcases (hp i).eq_or_lt with hz | h
    · rw [← hz, mul_zero]
      exact sub_nonneg.mpr (by rw [hz]; exact hmono i)
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_left (mul_nonneg ha.le h.le)
      (hm i h) (min_le_left _ _)).trans (hstep i h)
  have htime₁ : Real.log (K/ρ) ≤ (a : ℝ) * (α/(ρ*X)) := by
    calc
      Real.log (K/ρ) = A * (α/(ρ*X)) := by unfold A; field_simp
      _ ≤ (a : ℝ) * (α/(ρ*X)) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil A) (by positivity)
  have hfirst : P a ≤ ρ * X / K := by
    calc
      P a ≤ X * Real.exp (-(a * (α/(ρ*X)))) :=
        exponentialPhase P hinit hp hdrop₁ a
      _ ≤ X * Real.exp (-Real.log (K/ρ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htime₁)) hx.le
      _ = ρ * X / K := by
        rw [Real.exp_neg, Real.exp_log (div_pos hk hr), inv_div]
        ring
  -- The residual fractional coloring guarantees a constant decrease above D/η.
  have hdrop₂ (i : ℕ) (h : D/η < P i) :
      α / (K*(1+η)) ≤ P i - P (i+1) := by
    have hpos := (div_nonneg hD he.le).trans_lt h
    have hdepth : w i ≤ (1+η) * P i := by
      linarith only [hw' i, (div_lt_iff₀ he).mp h]
    calc
      α / (K*(1+η)) = α * P i / (K*((1+η) * P i)) := by
        rw [← mul_assoc K, mul_div_mul_right _ _ hpos.ne']
      _ ≤ α * P i / min (ρ*X) (K*w i) :=
        div_le_div_of_nonneg_left (mul_nonneg ha.le hpos.le) (hm i hpos)
          ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hdepth hk.le))
      _ ≤ P i - P (i+1) := hstep i hpos
  have htime₂ : ρ * X / K ≤ (b : ℝ) * (α/(K*(1+η))) := by
    calc
      ρ * X / K = B * (α/(K*(1+η))) := by
        unfold B
        field_simp
      _ ≤ (b : ℝ) * (α/(K*(1+η))) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil B) (by positivity)
  have hlast : P (a+b) ≤ D/η := by
    rcases additivePhase P hmono hdrop₂ a b with h | h
    · exact h
    · exact le_trans (by linarith only [h, hfirst, htime₂] : P (a+b) ≤ 0)
        (div_nonneg hD he.le)
  refine ⟨a+b, ?_, ?_⟩
  · rw [Nat.cast_add]
    calc
      (a : ℝ) + b ≤ A + 1 + (B + 1) :=
        add_le_add (Nat.ceil_lt_add_one hA).le (Nat.ceil_lt_add_one hB).le
      _ = ρ / α * (1 + Real.log (K/ρ) + η) * X + 2 := by unfold A B; ring
  · calc
      w (a+b) ≤ P (a+b) + D := hw' _
      _ ≤ D/η + D := add_le_add hlast le_rfl
      _ = (1+1/η)*D := by ring

end RectRound
