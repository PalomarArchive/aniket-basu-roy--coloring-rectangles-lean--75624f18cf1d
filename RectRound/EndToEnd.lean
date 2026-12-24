module

public import RectRound.Transfer
public import RectRound.IntegerOracle
public import RectRound.BitBounds
public import RectRound.Examples

@[expose] public section

/-!
# What is needed from outside the Section 6 argument?

The conditional existence theorems below have exactly one geometric premise:
the 6γ part of Theorem 1. It is used only through the residual transfer.
They are separate from the uniform guarantees for given routines in Results.
-/
namespace RectRound
open Finset ColoringRectangles Compression
noncomputable section

/-- Numerical part of Theorem 1 over a specified coordinate type. -/
def FractionalBound (α : Type) [LinearOrder α] : Prop :=
  ∀ {m : ℕ} [NeZero m] (S : Fin m → Compression.Rect α),
    chiF S ≤ 6 * gamma * (depth (points S) univ : ℝ)

variable {α : Type} [LinearOrder α]

theorem theorem3_of_fractional (H : FractionalBound α)
    {ρ ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} [NeZero n] (R : Fin n → Compression.Rect α),
      ∃ k : ℕ, Proper R k ∧ (k:ℝ) ≤
        (ρ * (1 + Real.log (K/ρ)) + ε) * chiF R + B * Real.log (2*n) := by
  obtain ⟨r,hr,B,hB,h⟩ := theorem3 hρ hK hε
  refine ⟨B,hB,?_⟩
  intro n inst R
  obtain ⟨F⟩ := residual_of_fractional H R
  obtain ⟨O⟩ := packing_exists (points R) (show 1 ≤ ρ by linarith)
  exact ⟨_,h R O F⟩

theorem corollary4_of_fractional (H : FractionalBound α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} [NeZero n] (R : Fin n → Compression.Rect α),
      ∃ k : ℕ, Proper R k ∧ (k:ℝ) ≤
        (2 + 2 * Real.log (4*gamma) + ε) * chiF R + B * Real.log (2*n) := by
  obtain ⟨ρ,r,hρ,hr,B,_,hB,h⟩ := corollary4 hε
  refine ⟨B,hB,?_⟩
  intro n inst R
  obtain ⟨F⟩ := residual_of_fractional H R
  obtain ⟨O⟩ := packing_exists (points R) (show 1 ≤ (ρ:ℝ) by linarith)
  exact ⟨_,h R O F⟩

/-- A full-family oracle on natural weights suffices. The bound applies
to every compliant oracle, even if its tie-breaking depends on the weights. -/
theorem integer_theorem3 {ρ ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ (r : ℚ) (hr : 1 < (r:ℝ)) (B : ℝ), 0 < B ∧
    ∀ {n : ℕ} [NeZero n] (R : Fin n → Compression.Rect α)
      (P : FullNatPacking (points R) ρ) (F : Residual (points R) K),
      let k := (rounding (points_span R) P.restrict.toPacking F hρ r hr).best
      Proper R k ∧ (k:ℝ) ≤ (ρ * (1 + Real.log (K/ρ)) + ε) * chiF R
        + B * Real.log (2*n) := by
  obtain ⟨r,hr,B,hB,h⟩ := theorem3 hρ hK hε
  exact ⟨r,hr,B,hB,fun R P F => h R P.restrict.toPacking F⟩

theorem integer_corollary5 {n : ℕ} [NeZero n] (R : Fin n → Compression.Rect α)
    (P : FullNatPacking (points R) (201/100)) :
    let k := explicitCost (points_span R) P.restrict.toPacking
    Proper R k ∧ (k:ℝ) < 55 * chiF R + 960 * Real.log n :=
  corollary5 R P.restrict.toPacking

end
end RectRound
