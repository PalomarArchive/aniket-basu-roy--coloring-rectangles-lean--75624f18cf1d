module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-!
# Coloring Rectangles

Two existence statements for finite indexed families of closed rectangles.
An intersection at even one point counts, and equal or degenerate rectangles
are allowed. The integer w is any upper bound on clique size. It can in
particular be taken to be the clique number. The two formulations of the
clique bound use finite subsets and forbidden injections, respectively.
Neither statement asserts a time bound or covers the packing-oracle results.
-/

/-- Theorem 1, existential part. Each rectangle is covered to weight exactly
one. The witnesses are indexed weighted independent sets. Their weights are
nonnegative rationals, and zero or repeated classes are allowed. -/
theorem ColoringRectanglesPaper.fractional
    (n w : ℕ) (l r b t : Fin n → ℝ)
    (hx : ∀ i, l i ≤ r i) (hy : ∀ i, b i ≤ t i)
    (hw : ∀ A : Finset (Fin n),
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        ∃ x y : ℝ, ((l i ≤ x ∧ x ≤ r i) ∧ (b i ≤ y ∧ y ≤ t i)) ∧
                   ((l j ≤ x ∧ x ≤ r j) ∧ (b j ≤ y ∧ y ≤ t j))) →
      A.card ≤ w) :
    ∃ (d : ℕ) (S : Fin d → Finset (Fin n)) (q : Fin d → ℚ),
      d ≤ n * (n + 1) ∧
      (∀ k, 0 ≤ q k) ∧
      (∀ k, ∀ i ∈ S k, ∀ j ∈ S k, i ≠ j →
        ¬ ∃ x y : ℝ, ((l i ≤ x ∧ x ≤ r i) ∧ (b i ≤ y ∧ y ≤ t i)) ∧
                     ((l j ≤ x ∧ x ≤ r j) ∧ (b j ≤ y ∧ y ≤ t j))) ∧
      (∀ i, (∑ k, if i ∈ S k then q k else 0) = 1) ∧
      ((∑ k, q k : ℚ) : ℝ) ≤ 6 * (3 + 2 * Real.sqrt 2) * (w : ℝ) := by
  sorry

/-- Theorem 2, existential part. Two intersecting rectangles with equal color
have the same index. The palette size uses natural-number division. -/
theorem ColoringRectanglesPaper.ordinary
    (n w : ℕ) (l r b t : Fin n → ℝ)
    (hx : ∀ i, l i ≤ r i) (hy : ∀ i, b i ≤ t i)
    (hw : ¬ ∃ f : Fin (w + 1) → Fin n,
      (∀ i j, f i = f j → i = j) ∧
      ∀ i j, i ≠ j → ∃ x y : ℝ,
        ((l (f i) ≤ x ∧ x ≤ r (f i)) ∧ (b (f i) ≤ y ∧ y ≤ t (f i))) ∧
        ((l (f j) ≤ x ∧ x ≤ r (f j)) ∧ (b (f j) ≤ y ∧ y ≤ t (f j)))) :
    ∃ c : Fin n → Fin (59468570 * w / 5963), ∀ i j (x y : ℝ),
      ((l i ≤ x ∧ x ≤ r i) ∧ (b i ≤ y ∧ y ≤ t i)) →
      ((l j ≤ x ∧ x ≤ r j) ∧ (b j ≤ y ∧ y ≤ t j)) →
      c i = c j → i = j := by
  sorry
