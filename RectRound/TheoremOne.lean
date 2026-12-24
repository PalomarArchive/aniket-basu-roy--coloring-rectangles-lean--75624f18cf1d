module

public import RectRound.Execution
public import RectRound.LPBasis

@[expose] public section

/-!
# Theorem 1, the finite LP construction

This module closes the last mathematical and encoding premises of the
execution theorem. It counts LP calls, rows, and output sizes. It contains
no implementation or running-time theorem for a rational LP solver.
-/

namespace RectRound
open Finset ColoringRectangles.Compression
noncomputable section
variable {n : ℕ} {α : Type} [LinearOrder α] [DenselyOrdered α] (R : Fin n → Rect α)

theorem LP.solvable : LP.Solvable R (n*n) := by
  intro U
  obtain ⟨w,h,D,p,s,g⟩ := LP.exists_grid R U (ready R)
  exact ⟨w,D,h,p,s,g⟩

omit [DenselyOrdered α] in
/-- Count both families of incidence rows, the two bounds per variable
and one possible zero-rate equation for each variable. -/
theorem LP.row_bound (U : Vertices n) :
    (LP.lowRows R U).card + (LP.highRows R).card + 3*n ≤ 2*n*n + 4*n := by
  have h : U.card ≤ n := by simpa using U.card_le_univ
  have h1 := (LP.lowRows_card R U).trans (Nat.mul_le_mul_right (n+1) h)
  have h2 := LP.highRows_card R
  nlinarith

/-- Every complete execution obeys the cost, support, and encoding bounds.
There is a complete execution starting from unit demands. -/
theorem theorem1_execution :
    (∃ l, LP.Execution R (n*n) (fun _ => 1) l) ∧
    (∀ l, LP.Execution R (n*n) (fun _ => 1) l →
      l.length ≤ n ∧ ∃ C : RationalColoring R, C.d ≤ l.length * (n+1) ∧
        (C.cost : ℝ) ≤ K * (depth (points R) univ : ℝ) ∧ LP.SmallWeights (n*n) C) :=
  ⟨LP.finish (LP.solvable R) (fun _ => zero_le_one),fun _ h => h.guarantee⟩

/-- Specializing to rational endpoints gives the manuscript's input
model. Each weight has a numerator of at most (n+1)n²+4 bits, and all
weights share one positive denominator of at most n³+1 bits. -/
theorem theorem1_lp :
    ∃ C : RationalColoring R, C.d ≤ n * (n+1) ∧
      (C.cost : ℝ) ≤ K * (depth (points R) univ : ℝ) ∧
      ∃ Q : ℕ, 0 < Q ∧ Q < 2^(n*(n*n)+1) ∧ ∀ j, ∃ a : ℕ,
        a < 2^((n+1)*(n*n)+4) ∧ (a : ℚ) = Q * C.wt j :=
  LP.of_solvable (LP.solvable R)

theorem theorem1_rational_input (S : Fin n → Rect ℚ) :
    chiF S ≤ 6 * gamma * (depth (points S) univ : ℝ) ∧
    ∃ C : RationalColoring S, C.d ≤ n * (n+1) ∧
      (C.cost : ℝ) ≤ K * (depth (points S) univ : ℝ) ∧ LP.SmallWeights (n*n) C :=
  ⟨theorem1 S,theorem1_lp S⟩
end
end RectRound
