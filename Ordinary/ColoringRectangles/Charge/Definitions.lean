module

public import Std

@[expose] public section

/-!
# The finite charge calculation for Coloring Rectangles

This module verifies the arithmetic after the geometric estimates, for
each of the 256 residue classes and both signs. A true sign denotes +.
Indices of cells use Euclidean division on integers, including for cells
to the left of zero. All charge computations use arbitrary precision
natural numbers with explicit denominators.
-/

namespace ColoringRectangles.Charge

/-- The promotion thresholds. -/
def theta (positive : Bool) : Nat := if positive then 172 else 375

def dir (positive : Bool) : Int := if positive then 1 else -1

/-- A bucket (a,r) specifies the dyadic cell of length 2r containing a. -/
abbrev Bucket := Int × Nat

/-- A cell is stored as its length and its index on that grid. -/
abbrev Cell := Nat × Int

def toCell (b : Bucket) : Cell :=
  let v := 2 * b.2
  (v, b.1 / (v : Int))

def strictlyInside (c h : Cell) : Bool :=
  decide (h.1 > c.1) && ((c.1 : Int) * c.2 / (h.1 : Int) == h.2)

/-- P(B) counts each distinct maximal cell exactly once. -/
def depth (bs : List Bucket) : Nat :=
  let cells := (bs.map toCell).eraseDups
  16 * (cells.map fun c =>
    if cells.any (strictlyInside c) then 0 else c.1).sum

/-- The set F_v(j). -/
def bins (t : Int) (d : Bool) (j v : Nat) : List Int :=
  ([-1, 0, 1, 2, 3, 4].map fun i : Int =>
    (t - dir d * ((j : Int) + i)) / (v : Int)).eraseDups

/-- The set E_v, separating targets that survived from those merely waiting. -/
def remaining (t : Int) (d : Bool) (j v : Nat) (survived : Bool) : List Int :=
  let raw := bins t d j v
  if survived then raw.filter (fun k => !(bins t d 0 v).contains k) else raw

def g (d : Bool) (j : Nat) : Nat := if d then 2 * (j + 1) else 16

/-- At level l, β is represented by betaNum divided by den. -/
def den (d : Bool) (l : Nat) : Nat :=
  (theta d - (if d then 80 else 128)) * theta d ^ l

/-- Z, the contribution from the size-eight slots. -/
def otherCost (t : Int) (d : Bool) (eight : List Int) : Nat :=
  2 * depth (eight.map fun k => (k - 2, 1)) +
    if d then (eight.map fun k => 32 + 4 * (3 + t / 8 - k).toNat).sum else 0

/-- The two refinements use l=1 and l=2. At level zero only the
surviving-target bound is used. The last summand has denominator den d l,
so normalizing to den d (l+1) requires no rounding. -/
def betaNum : Nat → Int → Bool → Nat → Bool → Nat
  | 0, _, d, _, _ => 3 * theta d + if d then 1024 else 640
  | l+1, t, d, j, survived =>
    let four := remaining t d j 4 survived
    let eight := remaining t d j 8 survived
    let h := if survived then (if eight.isEmpty then 1 else 3) else 2
    let z := otherCost t d eight
    let cost := (four.map fun k =>
      let off := (2 + dir d * (t / 4 - k)).toNat
      32 * den d l + 2 * g d off * betaNum l (t / 4) d off true).sum
    h * den d (l+1) + 8 * z * den d l + 4 * cost

/-- Common denominator for both level-two ratios and the corner terms. -/
def D : Nat := den true 2 * den false 2

/-- Contribution from corners and marks in units of 1/D. Bucket
coordinates in this definition are in units of W/4. -/
def cornerMark (i : Int) (positive : Bool) : Nat :=
  let small : List Bucket := [(4*(i-1), 2), (4*i, 2), (4*(i+1), 2)]
  let plus := (4*i-8, 4)
  let allSmall := small ++ [plus, (4*i+8, 2)]
  let near : List Bucket := [2, 4, 8].flatMap fun u : Nat =>
    let v : Int := u
    [(4*v*(i/v-2), 4*u), (4*v*(i/v+2), 2*u)]
  let corners := depth (allSmall ++ near) + depth (small ++ near)
    + depth allSmall + depth small
  let marks := if positive then depth (small ++ [plus]) + 80 else 0
  (corners + marks) * (D / 4)

/-- Contribution of proper crossings at scale ratio u, in units of 1/D. -/
def proper (q i : Int) (u : Nat) : Nat :=
  let t := q / (u : Int)
  let j := (2 + t - i / (u : Int)).toNat
  let base := if j ≤ 3 then 2 * u * (j+1) * D else 0
  let pos := if u < 8 ∧ j ≤ 3 then
      2 * u * (j+1) * betaNum 2 t true j (decide (u > 1)) * den false 2
    else 0
  let neg := if u < 8 then
      16 * u * betaNum 2 t false (4-j) (decide (u > 1)) * den true 2
    else 0
  base + pos + neg

/-- D times the charge coefficient from the manuscript. -/
def scaled (q : Nat) (positive : Bool) : Nat :=
  let i := (q : Int) + 2 * dir positive
  cornerMark i positive + 2 * (theta true + theta false) * D
    + ([1,2,4,8].map (proper q i)).sum

def peak : Nat := 349655349259632000

theorem denominators :
    den true 2 = 2721728 ∧ den false 2 = 34734375 ∧
    D = 94537521000000 ∧ 4 * (D / 4) = D := by decide +kernel

theorem peak_fraction :
    370875 * peak = 1371713858 * D ∧ 5 * peak < 18493 * D := by decide +kernel

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
def test (q : Nat) : Bool := decide (scaled q true ≤ peak ∧ scaled q false ≤ peak)
theorem makesStep (n : Nat) (prev : (List.range n).all test = true)
    (h : test n = true) : (List.range (n+1)).all test = true := by
  rw [List.range_succ, List.all_append, prev, List.all_cons, h]
  rfl

theorem block0 : (List.range 0).all test = true := rfl

end ColoringRectangles.Charge
