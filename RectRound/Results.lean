module

public import RectRound.Geometry
public import RectRound.Section61
public import RectRound.Section62

@[expose] public section

/-!
# Theorem 3 and Corollaries 4 and 5, numerical and feasibility guarantees

The palette sizes are defined by minima over finite sets of prefixes or
trial lengths. The proofs supply proper colorings using those palettes.
Theorem 3 and Corollary 4 take a family of residual fractional colorings
as input. Corollary 5 needs no such family. The last theorem uses a finite
search for a packing to remove the oracle for an existence assertion.
No declaration below makes a computational complexity claim.
-/
namespace RectRound
open Finset ColoringRectangles Compression
noncomputable section

def gamma : ℝ := 3 + 2 * Real.sqrt 2
def K : ℝ := 8 * gamma

theorem two_lt_K : 2 < K := by
  unfold K gamma
  linarith only [Real.sqrt_nonneg 2]

variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)

def Proper (R : Fin n → Compression.Rect α) (k : ℕ) :=
  ∃ c : Fin n → Fin k, ∀ u v, u ≠ v → (R u).meets (R v) → c u ≠ c v

/-- The independent sets in the fractional LP are exactly the pairwise
disjoint indexed subfamilies, with boundary contacts counting as meetings. -/
theorem indep_iff (A : Vertices n) :
    Indep (points R) A ↔ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ (R u).meets (R v) := by
  constructor
  · intro h u hu v hv ne meet
    obtain ⟨j,ju,jv⟩ := (points_meet R _ _).mp meet
    exact ne (card_le_one.mp (h j) u (mem_inter.mpr ⟨hu,ju⟩) v (mem_inter.mpr ⟨hv,jv⟩))
  · intro h j
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    obtain ⟨au,ju⟩ := mem_inter.mp hu
    obtain ⟨av,jv⟩ := mem_inter.mp hv
    exact h u au v av ne ((points_meet R _ _).mpr ⟨j,ju,jv⟩)

def chiF (R : Fin n → Compression.Rect α) := chi (points R)

theorem finish_rect : Finish (points R) :=
  fun U => complete R U _ (size_le (points R) U)

theorem proper_of_colors {k : ℕ} (hc : Colors (points R) univ k) : Proper R k := by
  obtain ⟨c,h,g⟩ := hc
  refine ⟨fun v => ⟨c v,h v (mem_univ _)⟩, ?_⟩
  intro u v ne meet eq
  obtain ⟨j,ju,jv⟩ := (points_meet R _ _).mp meet
  exact ne (g j u (mem_inter.mpr ⟨mem_univ _,ju⟩) v (mem_inter.mpr ⟨mem_univ _,jv⟩)
    (congrArg Fin.val eq))

theorem table_size (n : ℕ) : Fintype.card (Fin n × Fin n) ≤ n^2 := by
  simp [sq]

/-- The two constants are chosen before the family is quantified. The
only oracle calls used in determining the prefix budget have rational weights. -/
theorem theorem3 {ρ ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ (r : ℚ) (hr : 1 < (r:ℝ)) (B : ℝ), 0 < B ∧
    ∀ {n : ℕ} [NeZero n] {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)
      (O : Packing (points R) ρ) (F : Residual (points R) K),
      let k := (rounding (points_span R) O F hρ r hr).best
      Proper R k ∧ (k:ℝ) ≤ (ρ * (1 + Real.log (K/ρ)) + ε) * chiF R
        + B * Real.log (2*n) := by
  obtain ⟨r,η,hr,he,hcoef⟩ := choose_params hρ hK hε
  refine ⟨r,hr,overhead r η,overhead_pos hr he,?_⟩
  intro n inst α ord R O F
  let b := rounding (points_span R) O F hρ r hr
  refine ⟨proper_of_colors R (b.best_colors (finish_rect R)), ?_⟩
  have hx := chi_pos (points R) (points_span R)
  exact (prefix_bound (points_span R) O F hρ r hr (table_size n) hK he).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hx)) _)

/-- The ratio is strictly larger than two. No factor-two packing routine is
required. The specialization has a single uniform logarithmic coefficient. -/
theorem corollary4 {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ r : ℚ) (hρ : 2 < (ρ:ℝ)) (hr : 1 < (r:ℝ)) (B : ℝ),
    (ρ:ℝ) < K ∧ 0 < B ∧
    ∀ {n : ℕ} [NeZero n] {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)
      (O : Packing (points R) ρ) (F : Residual (points R) K),
      let k := (rounding (points_span R) O F hρ r hr).best
      Proper R k ∧ (k:ℝ) ≤ (2 + 2 * Real.log (4*gamma) + ε) * chiF R
        + B * Real.log (2*n) := by
  obtain ⟨ρ,hρ,hK,hc⟩ := choose_ratio_rat two_lt_K hε
  obtain ⟨r,hr,B,hB,h⟩ := theorem3 hρ hK (half_pos hε)
  refine ⟨ρ,r,hρ,hr,B,hK,hB,?_⟩
  intro n inst α ord R O F
  rw [show K/2 = 4*gamma by unfold K; ring] at hc
  obtain ⟨col,b⟩ := h R O F
  have hx : 0 ≤ chiF R := zero_le_one.trans (chi_pos (points R) (points_span R))
  exact ⟨col,b.trans (add_le_add_left (mul_le_mul_of_nonneg_right hc hx) _)⟩

variable [NeZero n]

/-- For every permitted oracle, the finite trial rule has this guarantee. -/
theorem corollary5 (O : Packing (points R) (201/100)) :
    let k := explicitCost (points_span R) O
    Proper R k ∧ (k:ℝ) < 55 * chiF R + 960 * Real.log n :=
  ⟨proper_of_colors R (explicit_colors (points_span R) O (finish_rect R)),
   explicit_cost_lt (points_span R) O (table_size n)⟩

/-- Unconditional numerical coloring result. The finite-search witness
is sufficient for existence, without any running-time bound. -/
theorem corollary5_exists : ∃ k : ℕ, Proper R k ∧ (k:ℝ) < 55 * chiF R + 960 * Real.log n := by
  obtain ⟨O⟩ := packing_exists (points R) (by norm_num : (1:ℝ) ≤ 201/100)
  exact ⟨_,corollary5 R O⟩

end
end RectRound
