module

public import RectRound.Phases
public import RectRound.Potential
public import RectRound.Parameters

@[expose] public section

/-!
# Color cost along a trajectory of residual point cliques

The index set of cliques stays fixed, including empty cliques. Each chosen
independent set hits every clique at most once. The hypothesis `hheavy`
measures the weight of those hits, with the stronger of the two guarantees
from the weighted packing algorithm and residual fractional coloring.
-/

namespace RectRound

/-- A concrete coefficient for the logarithmic additive term, valid also for n = 1. -/
noncomputable def overhead (r η : ℝ) : ℝ :=
  2 / Real.log 2 + 9973 * (1+1/η) * 2 / Real.log r

theorem overhead_pos {r η : ℝ} (hr : 1 < r) (he : 0 < η) : 0 < overhead r η := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := Real.log_pos hr
  unfold overhead
  positivity

theorem bound_additive {r η m : ℝ} {n : ℕ} (hr : 1 < r) (he : 0 < η)
    (hn : 1 ≤ n) (hm : 0 < m) (hM : m ≤ (n:ℝ)^2) :
    2 + 9973 * ((1+1/η) * (Real.log m / Real.log r)) ≤
      overhead r η * Real.log (2 * (n:ℝ)) := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hr
  have h2n : Real.log 2 ≤ Real.log (2 * (n:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith only [hn'])
  have hmn : Real.log m ≤ 2 * Real.log (2 * (n:ℝ)) := by
    have ha := Real.log_le_log hm hM
    rw [Real.log_pow] at ha
    norm_num at ha
    have hb := Real.log_le_log (show (0:ℝ) < n by linarith) (show (n:ℝ) ≤ 2*n by linarith)
    linarith only [ha, hb]
  calc
    _ = 2 / Real.log 2 * Real.log 2 +
        (9973 * (1+1/η) / Real.log r) * Real.log m := by
      rw [div_mul_cancel₀ _ h2.ne']; ring
    _ ≤ 2 / Real.log 2 * Real.log (2*(n:ℝ)) +
        (9973 * (1+1/η) / Real.log r) * (2 * Real.log (2 * (n:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left h2n (by positivity))
        (mul_le_mul_of_nonneg_left hmn (by positivity))
    _ = _ := by unfold overhead; ring

/-- A prefix of the trajectory, followed by ordinary coloring at cost
at most 9973 times the residual clique number, meets the stated bound. -/
theorem trajectory {J : Type} [Fintype J] [Nonempty J] {ρ K X r η : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hm : Fintype.card J ≤ n^2)
    (hρ : 2 < ρ) (hK : ρ < K) (hX : 1 ≤ X) (hr : 1 < r) (he : 0 < η)
    (z : ℕ → J → ℕ) (w : ℕ → ℕ)
    (hw : ∀ i j, z i j ≤ w i) (hmx : ∀ i, ∃ j, w i = z i j)
    (hw0 : (w 0:ℝ) ≤ X)
    (hh : ∀ i j, z (i+1) j ≤ z i j ∧ z i j ≤ z (i+1) j + 1)
    (hheavy : ∀ i, 0 < w i → (∑ j, (z i j : ℝ) * r ^ z i j) ≤
      min (ρ*X) (K*(w i:ℝ)) * ∑ j, ((z i j : ℝ) - (z (i+1) j : ℝ)) * r ^ z i j) :
    ∃ i : ℕ, (i:ℝ) + 9973*(w i:ℝ) ≤
      ρ / ((1-1/r)/Real.log r) * (1+Real.log (K/ρ)+η) * X +
        overhead r η * Real.log (2*n) := by
  let P := fun i => pot r (z i)
  let D := Real.log (Fintype.card J : ℝ) / Real.log r
  have hm0 : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 ≤ D := div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hr).le
  have hr0 := zero_lt_one.trans hr
  have ha := (div_pos zero_lt_one hr0).trans_le (alpha_lower hr)
  have hp (i : ℕ) : 0 ≤ P i := pot_nonneg hr (z i)
  have hupper (i : ℕ) : P i ≤ (w i:ℝ) := pot_le hr (z i) (hw i)
  have hlower (i : ℕ) : (w i:ℝ) ≤ P i + D := by
    obtain ⟨j, h⟩ := hmx i
    rw [h]
    exact le_pot_add hr (z i) j
  have hmono (i : ℕ) : P (i+1) ≤ P i := pot_mono hr (fun j => (hh i j).1)
  have hstep (i : ℕ) (h : 0 < P i) :
      ((1-1/r)/Real.log r) * P i / min (ρ*X) (K*(w i:ℝ)) ≤ P i - P (i+1) := by
    have hwpos := h.trans_le (hupper i)
    have hpρ : 0 < ρ := by linarith only [hρ]
    have hpX : 0 < X := by linarith only [hX]
    have hL := lt_min (mul_pos hpρ hpX) (mul_pos (hpρ.trans hK) hwpos)
    exact decrease hr hL (z i) (z (i+1)) (hh i) (hheavy i (Nat.cast_pos.mp hwpos))
  obtain ⟨i, hi, hw'⟩ := phases hρ hK hX ha hD he P (fun i => (w i : ℝ))
    ((hupper 0).trans hw0) hp hupper hlower hstep hmono
  refine ⟨i, ?_⟩
  have hrest := bound_additive hr he hn hm0 (by exact_mod_cast hm)
  unfold D at hw'
  linarith only [hi, hw', hrest]

end RectRound
