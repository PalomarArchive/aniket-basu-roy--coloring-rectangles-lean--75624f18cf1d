module

public import RectRound.Fraction
public import ColoringRectangles.Compression

@[expose] public section

/-!
# A linear system on minimal rectangles

Crossing is strict containment in opposite directions on the two axes.
Repeated indices and degenerate rectangles require no perturbation.
The constraints are written over all heights and points for convenience.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
namespace RectRound.LP
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

def Cross (i j : Fin n) : Prop :=
  (R j).left < (R i).left ∧ (R i).right < (R j).right ∧
  (R i).bottom < (R j).bottom ∧ (R j).top < (R i).top

instance crossDec (i j : Fin n) : Decidable (Cross R i j) := by
  unfold Cross; infer_instance

def minimal (U : Vertices n) : Vertices n :=
  U.filter fun j => ∀ i ∈ U, ¬Cross R i j

theorem minimal_sub (U : Vertices n) : minimal R U ⊆ U := filter_subset _ _

theorem minimal_free (U : Vertices n) : ∀ i ∈ minimal R U, ∀ j ∈ minimal R U, ¬Cross R i j :=
  fun i hi _ hj => (mem_filter.mp hj).2 i (minimal_sub R U hi)

/-- Feasibility of the rate linear program on U. -/
structure Feasible (U : Vertices n) (w : Fin n → ℚ) : Prop where
  nn : ∀ i, 0 ≤ w i
  small : ∀ i, w i ≤ 1
  supp : ∀ i, 0 < w i → i ∈ minimal R U
  cover : ∀ i ∈ U, ∀ y, (R i).bottom ≤ y ∧ y ≤ (R i).top →
      1 ≤ ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0
  point : ∀ x y, (∑ i : Fin n, if (R i).atPoint x y then w i else 0) ≤ 2

theorem Feasible.hpoint {R : Fin n → Rect α} {U : Vertices n} {w : Fin n → ℚ}
    (h : Feasible R U w) (A : Vertices n) (x y : α) :
    (∑ i ∈ A, if (R i).atPoint x y then w i else 0) ≤ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_).trans (h.point x y)
  intro i _ _
  split
  · exact h.nn i
  · exact le_rfl

end RectRound.LP
