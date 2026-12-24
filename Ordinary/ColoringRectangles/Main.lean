module

public import ColoringRectangles.Bridge
public import ColoringRectangles.Finish
public import ColoringRectangles.Compression
public import ColoringRectangles.Ranking

@[expose] public section

/-!
# Ordinary coloring of closed axis-parallel rectangles

The integer-grid version is stated using point depth. The transfer theorem
only uses pairwise intersection to formulate the input clique bound.
-/
namespace ColoringRectangles
open Layer Geometry WitnessBridge

variable {n w : Nat}

theorem buildRounds (R : Fin n → Rect) (rank : ∀ i j, i ≠ j → RankedPair (R i) (R j)) :
    Ordinary.RoundsAvailable R (List.finRange n) := by
  intro l sub _ d _ depth
  obtain ⟨F,h₁,h₂,_⟩ := Bridge.makeFamily depth
  subst l R
  have nd := sub.nodup (Bridge.finNodup n)
  have r : Bridge.Ranked F := fun i _ j _ => rank i j
  have res := Traversal.round (Bridge.data F r nd depth)
  rw [Bridge.rect_eq] at res
  exact res

theorem gridColoring (R : Fin n → Rect) (depth : DepthAtMost R w) :
    ∃ c : Fin n → Fin (59468570*w / 5963), ∀ i j x y,
      (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j := by
  have rounds := buildRounds (Ranking.separate R) (fun _ _ => Ranking.ranked R)
  obtain ⟨c,col⟩ := Ordinary.ordinary _ (Ranking.depth depth) rounds
  exact ⟨c,fun i j _ _ hi hj => col i j _ _ (Ranking.liftPoint hi) (Ranking.liftPoint hj)⟩

universe u
variable {α : Type u} [LE α]

/-- The ordinary coloring bound, with explicit quantification over the input
order. In particular the coordinate type can be the ordered real line. -/
theorem ordinaryColoring
    (trans : ∀ ⦃a b c : α⦄, a ≤ b → b ≤ c → a ≤ c)
    (total : ∀ a b : α, a ≤ b ∨ b ≤ a)
    (R : Fin n → Compression.Rect α) (clique : Compression.CliqueAtMost R w) :
    ∃ c : Fin n → Fin (59468570*w / 5963), ∀ i j x y,
      (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j :=
  Compression.transfer (fun R depth => gridColoring R depth) trans total R clique

theorem fewerThan9973
    (trans : ∀ ⦃a b c : α⦄, a ≤ b → b ≤ c → a ≤ c)
    (total : ∀ a b : α, a ≤ b ∨ b ≤ a)
    (R : Fin n → Compression.Rect α) (clique : Compression.CliqueAtMost R w) (pos : 0 < w) :
    ∃ k < 9973*w, ∃ c : Fin n → Fin k, ∀ i j, i ≠ j →
      (R i).meets (R j) → c i ≠ c j := by
  obtain ⟨c,h⟩ := ordinaryColoring trans total R clique
  refine ⟨59468570*w / 5963,by omega,c,?_⟩
  rintro i j ne ⟨x,y,hi,hj⟩ eq
  exact ne (h i j x y hi hj eq)

end ColoringRectangles
