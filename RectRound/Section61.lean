module

public import RectRound.Oracle
public import RectRound.Runs
public import RectRound.Trajectory

@[expose] public section

/-! The actual class selection rule and its best prefix. Neither the weights
nor the choice of prefix used to define the palette budget depends on χ_f. -/

namespace RectRound
open Finset
noncomputable section

variable {n : ℕ} {J : Type} [Fintype J] {C : J → Vertices n} {ρ K : ℝ}
variable (cov : Spans C) (O : Packing C ρ) (F : Residual C K)
    (hρ : 2 < ρ) (r : ℚ) (hr : 1 < (r:ℝ))

def prices (C : J → Vertices n) (r : ℚ) (U : Vertices n) (j : J) :=
  (r:ℝ) ^ size C U j

def stage (O : Packing C ρ) (F : Residual C K) (r : ℚ) (U : Vertices n) :=
  both O F U (weight C (prices C r U))

include cov hρ hr in
theorem stage_spec (U : Vertices n) :
    Valid C U (stage O F r U) ∧
    (∑ j, (size C U j : ℝ) * (r:ℝ)^size C U j) ≤
      min (ρ * chi C) (K * depth C U) *
        ∑ j, (size C (stage O F r U) j : ℝ) * (r:ℝ)^size C U j := by
  obtain ⟨hu,hp⟩ := weight_spec (p := prices C r U) cov
    (fun j => pow_pos (zero_lt_one.trans hr) _) (fun j => ⟨r ^ size C U j, by simp [prices]⟩)
  have b := both_spec O F (by linarith : 0 ≤ ρ) U hu hp
  rw [total_weight, total_weight] at b
  exact b

def rounding (cov : Spans C) (O : Packing C ρ) (F : Residual C K)
    (hρ : 2 < ρ) (r : ℚ) (hr : 1 < (r:ℝ)) : Run C :=
  Run.make (fun _ => stage O F r) (fun _ U => (stage_spec cov O F hρ r hr U).1)

variable [Nonempty J] [NeZero n]
include hρ hr in
theorem prefix_bound (hm : Fintype.card J ≤ n^2) (hK : ρ < K) {η : ℝ} (he : 0 < η) :
    ((rounding cov O F hρ r hr).best : ℝ) ≤
      ρ / ((1-1/(r:ℝ))/Real.log (r:ℝ)) * (1+Real.log (K/ρ)+η) * chi C +
        overhead r η * Real.log (2*n) := by
  let b := rounding cov O F hρ r hr
  let z := fun i => size C (b.U i)
  let w := fun i => depth C (b.U i)
  have init : (w 0 : ℝ) ≤ chi C := by
    unfold w
    rw [b.start]
    exact depth_le_chi C
  have heavy (i : ℕ) (_ : 0 < w i) :
      (∑ j, (z i j : ℝ) * (r:ℝ)^z i j) ≤ min (ρ*chi C) (K*(w i:ℝ)) *
        ∑ j, ((z i j : ℝ) - (z (i+1) j : ℝ)) * (r:ℝ)^z i j := by
    simp only [z, b.drop]
    exact (stage_spec cov O F hρ r hr (b.U i)).2
  obtain ⟨i,hi⟩ := trajectory (Nat.pos_of_ne_zero (NeZero.ne n)) hm hρ hK
    (chi_pos C cov) hr he z w (fun i => size_le C (b.U i))
    (fun i => depth_eq C (b.U i)) init b.hits heavy
  apply le_trans _ hi
  exact_mod_cast b.best_le i

end
end RectRound
