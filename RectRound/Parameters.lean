module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed parameters for Section 6.1

The choice of `r` is rational. An upper bound of `r` on the reciprocal of
the decrease factor replaces a limiting argument. The specialization of
the packing ratio to a value near two also uses an open interval of
rational values. Neither choice depends on the input size.
-/

namespace RectRound

/-- The decrease factor is positive and at least the reciprocal of the base. -/
theorem alpha_lower {r : ℝ} (hr : 1 < r) :
    1/r ≤ (1-1/r)/Real.log r := by
  have hr0 : 0 < r := by linarith
  rw [le_div_iff₀ (Real.log_pos hr), div_mul_eq_mul_div, one_mul]
  calc
    Real.log r / r ≤ (r-1)/r :=
      div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hr0) hr0.le
    _ = 1-1/r := by rw [sub_div, div_self hr0.ne']

/-- For a fixed ratio, split the slack equally between the auxiliary
threshold parameter and the approximation of the decrease factor. -/
theorem choose_params {ρ K ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ (r : ℚ) (η : ℝ), 1 < (r:ℝ) ∧ 0 < η ∧
      ρ / ((1-1/(r:ℝ))/Real.log (r:ℝ)) * (1+Real.log (K/ρ)+η) ≤
        ρ * (1+Real.log (K/ρ))+ε := by
  have hp : 0 < ρ := by linarith
  have hl := Real.log_nonneg ((one_le_div hp).mpr hK.le)
  let η := (ε/2)/ρ
  have he : 0 < η := by unfold η; positivity
  let C := 1 + Real.log (K/ρ) + η
  have hc : 0 < C := by unfold C; positivity
  have hwidth : 0 < (ε/2)/(ρ*C) := by positivity
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_add_of_pos_right 1 hwidth)
  refine ⟨r, η, hr, he, ?_⟩
  have hr0 : 0 < (r:ℝ) := by linarith
  have hslack : ((r:ℝ)-1) * (ρ*C) < ε/2 := by
    apply (lt_div_iff₀ (mul_pos hp hc)).mp
    linarith only [hr']
  have hη : ρ * η = ε/2 := by unfold η; field_simp
  calc
    ρ / ((1-1/(r:ℝ))/Real.log (r:ℝ)) * C
        ≤ ρ / (1/(r:ℝ)) * C :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hp.le (by positivity) (alpha_lower hr)) hc.le
    _ = ρ * (r:ℝ) * C := by rw [one_div, div_inv_eq_mul]
    _ ≤ ρ * (1 + Real.log (K/ρ)) + ε := by
      unfold C at hslack ⊢
      linarith only [hslack, hη]

/-- A rational ratio strictly above two suffices for Corollary 4. -/
theorem choose_ratio_rat {K ε : ℝ} (hK : 2 < K) (hε : 0 < ε) :
    ∃ ρ : ℚ, 2 < (ρ:ℝ) ∧ (ρ:ℝ) < K ∧
      (ρ:ℝ) * (1+Real.log (K/(ρ:ℝ))) + ε/2 ≤ 2+2*Real.log (K/2) + ε := by
  have hk : 0 < K := by linarith
  have htwo : (0:ℝ) < 2 := by positivity
  have hl := Real.log_nonneg ((one_le_div htwo).mpr hK.le)
  let C := 1+Real.log (K/2)
  have hc : 0 < C := by unfold C; positivity
  have hwidth : 0 < (ε/2)/C := by positivity
  obtain ⟨ρ, hr, hr'⟩ := exists_rat_btwn (lt_min hK (lt_add_of_pos_right 2 hwidth))
  obtain ⟨hrK, hrε⟩ := lt_min_iff.mp hr'
  refine ⟨ρ, hr, hrK, ?_⟩
  have hp := htwo.trans hr
  have hslack : ((ρ:ℝ) - 2) * C < ε/2 := by
    apply (lt_div_iff₀ hc).mp
    linarith only [hrε]
  have hmono := Real.log_le_log (div_pos hk hp)
    (div_le_div_of_nonneg_left hk.le htwo hr.le)
  unfold C at hslack
  linarith only [hslack, mul_le_mul_of_nonneg_left hmono hp.le]

/-- The ratio in the real-valued form used in the statement of Theorem 3. -/
theorem choose_ratio {K ε : ℝ} (hK : 2 < K) (hε : 0 < ε) :
    ∃ ρ : ℝ, 2 < ρ ∧ ρ < K ∧
      ρ * (1+Real.log (K/ρ)) + ε/2 ≤ 2+2*Real.log (K/2) + ε := by
  obtain ⟨ρ, h⟩ := choose_ratio_rat hK hε
  exact ⟨ρ, h⟩

end RectRound
