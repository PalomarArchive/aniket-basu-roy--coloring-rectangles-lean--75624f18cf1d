module

public import ColoringRectangles.Layer

@[expose] public section

/-!
# Geometry for the dyadic promotion and charging argument

All coordinates are natural numbers, as after ranking. We use closed
intervals. A direction is true for vertical and false for horizontal.
A transverse endpoint is false for left or bottom and true for right or top.

The transfer lemma preserves the actual endpoint of the supporting source.
Only a vertical base arrow can be omitted. The source's base flag and mark
height are held fixed throughout the transfer.
-/
namespace ColoringRectangles.Geometry
open ColoringRectangles.Layer

def XSpan (S T : Rect) : Prop := S.left < T.left ∧ T.right < S.right
def YSpan (S T : Rect) : Prop := S.bottom < T.bottom ∧ T.top < S.top

def Cross (d : Bool) (S T : Rect) : Prop :=
  if d then YSpan S T ∧ XSpan T S else XSpan S T ∧ YSpan T S

def Endpoint (d : Bool) (S : Rect) (e : Bool) : Nat :=
  if d then (if e then S.right else S.left) else (if e then S.top else S.bottom)

def UnitArrow (d : Bool) (S T : Rect) (e : Bool) : Prop :=
  if d then YSpan S T ∧ T.X (Endpoint d S e)
  else XSpan S T ∧ T.Y (Endpoint d S e)

def Arrow (d : Bool) (S T : Rect) : Prop := ∃ e, UnitArrow d S T e

def Omitted (d : Bool) (T : Rect) (base : Bool) (y : Nat) : Prop :=
  d = true ∧ base = true ∧ T.Y y

def Retained (d : Bool) (S T : Rect) (base : Bool) (y : Nat) (e : Bool) : Prop :=
  UnitArrow d S T e ∧ ¬ Omitted d T base y

/-- Only same-side endpoint inequalities are needed. Ranking all endpoints
makes these automatic for any pair of distinct vertices. -/
def RankedPair (S T : Rect) : Prop :=
  S.left ≠ T.left ∧ S.right ≠ T.right ∧ S.bottom ≠ T.bottom ∧ S.top ≠ T.top

def Meet (S T : Rect) : Prop := ∃ x y, S.atPoint x y ∧ T.atPoint x y

def Contains (S T : Rect) : Prop := ∀ x y, T.atPoint x y → S.atPoint x y

def Corner (S T : Rect) (i j : Bool) : Prop :=
  T.atPoint (Endpoint true S i) (Endpoint false S j)

def AnyCorner (S T : Rect) : Prop := ∃ i j, Corner S T i j

def Mark (S T : Rect) (y : Nat) (e : Bool) : Prop :=
  T.atPoint (Endpoint true S e) y

variable {S R T : Rect} {d e base : Bool} {y : Nat}

theorem RankedPair.symm (h : RankedPair S T) : RankedPair T S :=
  ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩

theorem Meet.symm (h : Meet S T) : Meet T S := by
  obtain ⟨x,z,s,t⟩ := h
  exact ⟨x,z,t,s⟩

theorem crossReverse (h : Cross d S T) : Cross (!d) T S := by
  cases d <;> exact ⟨h.2, h.1⟩

theorem crossUnits (h : Cross d S T) (side : Bool) : UnitArrow d S T side := by
  have sx := S.widthOK
  have sy := S.heightOK
  cases d <;> cases side <;>
    simp only [Cross, UnitArrow, if_true, Bool.false_eq_true, if_false, XSpan, YSpan,
      Endpoint, Rect.X, Rect.Y] at * <;> omega

theorem unitTransfer (hu : UnitArrow d S R e) (hc : Cross d R T) : UnitArrow d S T e := by
  cases d <;>
    simp only [Cross, UnitArrow, if_true, Bool.false_eq_true, if_false, XSpan, YSpan,
      Rect.X, Rect.Y] at hu hc ⊢ <;> omega

/-- A fixed endpoint unit supporting R remains a retained endpoint unit
against T whenever R properly crosses T in the trigger direction. -/
theorem retainedTransfer (hu : Retained d S R base y e) (hc : Cross d R T) :
    Retained d S T base y e := by
  refine ⟨unitTransfer hu.1 hc, ?_⟩
  rintro ⟨rfl,hb,hy⟩
  apply hu.2
  refine ⟨rfl,hb,?_⟩
  change YSpan R T ∧ XSpan T R at hc
  unfold YSpan at hc
  unfold Rect.Y at hy ⊢
  omega

/-- In the vertical fiber all intermediate projections contain the same
abscissa. This is where the witness count is used. -/
theorem verticalFiber (hu : Retained true S R base y e) : R.X (Endpoint true S e) :=
  hu.1.2

/-- In the horizontal fiber all intermediate rectangles contain a single
point. The abscissa may be any abscissa of T. -/
theorem horizontalFiber (hu : Retained false S R base y e) (hc : Cross false R T)
    {x : Nat} (hx : T.X x) : R.atPoint x (Endpoint false S e) := by
  refine ⟨?_,hu.1.2⟩
  change XSpan R T ∧ YSpan T R at hc
  unfold XSpan at hc
  unfold Rect.X at hx ⊢
  omega

/-- In an omitted arrow every endpoint unit gives an actual mark. -/
theorem markFromOmission (h : UnitArrow d S T e) (ho : Omitted d T base y) :
    Mark S T y e := by
  obtain ⟨rfl,_,hy⟩ := ho
  exact ⟨h.2,hy⟩

theorem bothMarks (h : Cross d S T) (ho : Omitted d T base y) :
    Mark S T y false ∧ Mark S T y true :=
  ⟨markFromOmission (crossUnits h false) ho, markFromOmission (crossUnits h true) ho⟩

end ColoringRectangles.Geometry
namespace ColoringRectangles.Geometry
open ColoringRectangles.Layer
variable {S R T : Rect} {d e base : Bool} {y : Nat}

theorem twoUnitsCross (hr : RankedPair S T)
    (hl : UnitArrow d S T false) (hh : UnitArrow d S T true) : Cross d S T := by
  cases d <;>
    simp only [RankedPair, Cross, UnitArrow, Endpoint, XSpan, YSpan, Rect.X, Rect.Y,
      Bool.false_eq_true, if_true, if_false] at hr hl hh ⊢ <;> omega

theorem nonproperUnique (hr : RankedPair S T) (hn : ¬ Cross d S T)
    {f : Bool} (he : UnitArrow d S T e) (hf : UnitArrow d S T f) : e = f := by
  cases e <;> cases f
  · rfl
  · exact False.elim (hn (twoUnitsCross hr he hf))
  · exact False.elim (hn (twoUnitsCross hr hf he))
  · rfl

def SideCovered (d : Bool) (S T : Rect) (i : Bool) : Prop :=
  if d then ∀ j, Corner T S i j else ∀ j, Corner T S j i

theorem nonproperDiagonal (ha : Arrow d S T) (hn : ¬ Cross d S T) :
    Corner T S false false ∨ Corner T S true true := by
  obtain ⟨side,hs⟩ := ha
  have sx := S.widthOK
  have sy := S.heightOK
  have tx := T.widthOK
  have ty := T.heightOK
  cases d <;> cases side <;>
    simp only [UnitArrow, Cross, Endpoint, XSpan, YSpan, Rect.X, Rect.Y,
      if_true, if_false, Bool.false_eq_true, Corner, Rect.atPoint] at hs hn ⊢ <;> omega

theorem nonproperSide (ha : Arrow d S T) (hn : ¬ Cross d S T) :
    ∃ i, SideCovered d S T i := by
  obtain ⟨i, hi⟩ : ∃ i, Corner T S i i := by
    rcases nonproperDiagonal ha hn with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨e,he⟩ := ha
  have tx := T.widthOK
  have ty := T.heightOK
  refine ⟨i,?_⟩
  cases d <;> simp only [SideCovered, Bool.false_eq_true, if_false, if_true] <;>
    intro j <;> cases j <;>
    simp only [Corner, Rect.atPoint, Rect.X, Rect.Y, UnitArrow, Endpoint,
      Bool.false_eq_true, if_true, if_false, XSpan, YSpan] at hi he ⊢ <;> omega

theorem xDichotomy (hm : Meet S T) : XSpan S T ∨ ∃ i, T.X (Endpoint true S i) := by
  obtain ⟨x,z,⟨sx,_⟩,⟨tx,_⟩⟩ := hm
  by_cases h : XSpan S T
  · exact Or.inl h
  right
  by_cases l : T.X S.left
  · exact ⟨false,l⟩
  refine ⟨true,?_⟩
  change T.X S.right
  unfold XSpan at h
  unfold Rect.X at l sx tx ⊢
  omega

theorem yDichotomy (hm : Meet S T) : YSpan S T ∨ ∃ j, T.Y (Endpoint false S j) := by
  obtain ⟨x,z,⟨_,sy⟩,⟨_,ty⟩⟩ := hm
  by_cases h : YSpan S T
  · exact Or.inl h
  right
  by_cases l : T.Y S.bottom
  · exact ⟨false,l⟩
  refine ⟨true,?_⟩
  change T.Y S.top
  unfold YSpan at h
  unfold Rect.Y at l sy ty ⊢
  omega

/-- The geometric disjunction for unequal lengths. The only containment
exception is in the order S contains T. -/
theorem unequalCases (hm : Meet S T) :
    AnyCorner S T ∨ Contains S T ∨ ∃ u, Arrow u S T := by
  rcases xDichotomy hm with hx | ⟨i,hx⟩ <;> rcases yDichotomy hm with hy | ⟨j,hy⟩
  · right; left
    intro x z h
    unfold XSpan at hx
    unfold YSpan at hy
    unfold Rect.atPoint Rect.X Rect.Y at h ⊢
    omega
  · exact Or.inr (Or.inr ⟨false,j,hx,hy⟩)
  · exact Or.inr (Or.inr ⟨true,i,hy,hx⟩)
  · exact Or.inl ⟨i,j,hx,hy⟩

end ColoringRectangles.Geometry
namespace ColoringRectangles.Geometry
open ColoringRectangles.Layer
variable {S T : Rect}

/-- A pair can pay through two different corner incidences even when
one and the same rectangle owns both corners. -/
def TwoCorners (S T : Rect) : Prop :=
  (∃ i j k l, Corner S T i j ∧ Corner S T k l ∧ (i ≠ k ∨ j ≠ l)) ∨
  (∃ i j k l, Corner T S i j ∧ Corner T S k l ∧ (i ≠ k ∨ j ≠ l)) ∨
  (AnyCorner S T ∧ AnyCorner T S)

theorem TwoCorners.symm (h : TwoCorners S T) : TwoCorners T S := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h.2,h.1⟩)

private theorem xSpanCases (hm : Meet S T) (hx : XSpan S T) :
    TwoCorners S T ∨ Cross false S T := by
  rcases yDichotomy hm.symm with hy | ⟨j,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  left; right; left
  have hw := T.widthOK
  unfold XSpan at hx
  exact ⟨false,j,true,j,⟨show S.X T.left by unfold Rect.X; omega,hy⟩,
    ⟨show S.X T.right by unfold Rect.X; omega,hy⟩, Or.inl (by decide)⟩

private theorem ySpanCases (hm : Meet S T) (hy : YSpan S T) :
    TwoCorners S T ∨ Cross true S T := by
  rcases xDichotomy hm.symm with hx | ⟨i,hx⟩
  · exact Or.inr ⟨hy,hx⟩
  left; right; left
  have ht := T.heightOK
  unfold YSpan at hy
  exact ⟨i,false,i,true,⟨hx,show S.Y T.bottom by unfold Rect.Y; omega⟩,
    ⟨hx,show S.Y T.top by unfold Rect.Y; omega⟩, Or.inr (by decide)⟩

/-- The geometric disjunction for equal lengths. -/
theorem equalCases (hm : Meet S T) :
    TwoCorners S T ∨ Cross true S T ∨ Cross false S T := by
  rcases xDichotomy hm with hx | ⟨i,hx⟩
  · rcases xSpanCases hm hx with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  rcases yDichotomy hm with hy | ⟨j,hy⟩
  · rcases ySpanCases hm hy with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases xDichotomy hm.symm with tx | ⟨k,tx⟩
  · rcases xSpanCases hm.symm tx with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (crossReverse h))
  rcases yDichotomy hm.symm with ty | ⟨l,ty⟩
  · rcases ySpanCases hm.symm ty with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (crossReverse h))
  exact Or.inl (Or.inr (Or.inr ⟨⟨i,j,hx,hy⟩,⟨k,l,tx,ty⟩⟩))

end ColoringRectangles.Geometry

/-!
## A half-unit charge matrix for single edges

The pairwise bound below deliberately allows overpayment. This makes the
disjoint special cases of the rule unnecessary in the summation. The two
half units of a corner edge can be placed on any two distinct incidences.
The matrix still allows at most one half unit per equal-size incidence.
-/
namespace ColoringRectangles.Geometry
open ColoringRectangles.Layer
noncomputable section
open Classical

structure Placed where
  rect : Rect
  size : Nat
  cell : Int
  sign : Bool
  base : Bool
  mark : Nat
  positiveBase : base = true → sign = true

def Placed.slot (S : Placed) : Int := S.cell + (if S.sign then 2 else -2)

/-- The signed cell order implied by strict label order at the common scale. -/
def OrderAtTie (S T : Placed) : Prop :=
  S.slot = T.slot ∧
  (Cross true S.rect T.rect → S.cell ≤ T.cell) ∧
  (Cross true T.rect S.rect → T.cell ≤ S.cell)

def bit (p : Prop) : Nat := if p then 1 else 0
def incidences (S T : Rect) : Nat :=
  bit (Corner S T false false) + bit (Corner S T false true) +
  bit (Corner S T true false) + bit (Corner S T true true)

private theorem oneBit {p : Prop} (h : p) : bit p = 1 := if_pos h

theorem oneCornerBound {S T : Rect} (h : AnyCorner S T) : 1 ≤ incidences S T := by
  obtain ⟨i,j,h⟩ := h
  unfold incidences
  cases i <;> cases j <;> rw [oneBit h] <;> omega

private theorem sameOwner {S T : Rect}
    (h : ∃ i j k l, Corner S T i j ∧ Corner S T k l ∧ (i ≠ k ∨ j ≠ l)) :
    2 ≤ incidences S T := by
  obtain ⟨i,j,k,l,h₁,h₂,hne⟩ := h
  unfold incidences
  cases i <;> cases j <;> cases k <;> cases l <;>
    first | (simp at hne; done) | (rw [oneBit h₁, oneBit h₂]; omega)

theorem cornerSplit {S T : Rect} (h : TwoCorners S T) :
    2 ≤ incidences S T + incidences T S := by
  rcases h with h|h|h
  · have := sameOwner h
    omega
  · have := sameOwner h
    omega
  · exact Nat.add_le_add (oneCornerBound h.1) (oneCornerBound h.2)

/-- The first argument receives the charge. -/
def cornerPart (S T : Placed) : Nat :=
  if S.size = T.size then incidences S.rect T.rect
  else if T.size < S.size then 2 * bit (AnyCorner S.rect T.rect)
  else 2 * bit (T.size < 16*S.size ∧
       (Corner S.rect T.rect false false ∨ Corner S.rect T.rect true true))

def markPart (S T : Placed) : Nat :=
  if S.base = true ∧ (T.size < S.size ∨ (T.size = S.size ∧ T.sign = true)) then
    (bit (Mark S.rect T.rect S.mark false) + bit (Mark S.rect T.rect S.mark true)) *
      (if 16*T.size ≤ S.size then 2 else 1)
  else 0

/-- T sends a retained arrow to S. Smaller ratios require a proper crossing.
In a tie the direction must be the sign of the source, and a positive
source is used only against another positive rectangle. -/
def eligible (S T : Placed) : Prop :=
  ∃ d e, Retained d T.rect S.rect T.base T.mark e ∧
    (S.size < T.size ∨ (T.size = S.size ∧ d = T.sign ∧
      (T.sign = true → S.sign = true))) ∧
    (16*S.size ≤ T.size ∨ Cross d T.rect S.rect)

def halfCost (S T : Placed) : Nat := cornerPart S T + markPart S T + 2 * bit (eligible S T)

variable {S T : Placed} {d : Bool}

private theorem byEligible (h : eligible S T) : 2 ≤ halfCost S T := by
  unfold halfCost
  rw [oneBit h]
  omega

private theorem byMarks (h : Omitted d T.rect S.base S.mark)
    (hp : T.size < S.size ∨ (T.size = S.size ∧ T.sign = true))
    (hm : Mark S.rect T.rect S.mark false ∧ Mark S.rect T.rect S.mark true) :
    2 ≤ halfCost S T := by
  unfold halfCost markPart
  rw [if_pos (And.intro h.2.1 hp), oneBit hm.1, oneBit hm.2]
  split <;> omega

private theorem byFarMark (h : Omitted d T.rect S.base S.mark)
    (lt : T.size < S.size) (hf : 16*T.size ≤ S.size) {e : Bool}
    (hm : Mark S.rect T.rect S.mark e) : 2 ≤ halfCost S T := by
  unfold halfCost markPart
  rw [if_pos (And.intro h.2.1 (Or.inl lt)), if_pos hf]
  cases e <;> rw [oneBit hm] <;> omega

private theorem byProper (hc : Cross d S.rect T.rect)
    (ord : T.size < S.size ∨ (S.size = T.size ∧ d = S.sign ∧
      (S.sign = true → T.sign = true))) : 2 ≤ halfCost S T + halfCost T S := by
  by_cases h : Omitted d T.rect S.base S.mark
  · have hp : T.size < S.size ∨ (T.size = S.size ∧ T.sign = true) := by
      rcases ord with lt | ⟨eq,hd,ho⟩
      · exact Or.inl lt
      · exact Or.inr ⟨eq.symm,ho (hd.symm.trans h.1)⟩
    have := byMarks h hp (bothMarks hc h)
    omega
  · have := byEligible (S := T) (T := S)
      ⟨d,false,⟨crossUnits hc false,h⟩,ord,Or.inr hc⟩
    omega

end
end ColoringRectangles.Geometry

namespace ColoringRectangles.Geometry
open ColoringRectangles.Layer
noncomputable section
open Classical

variable {S T : Placed}

/-- For unequal overlapping intervals S is the larger member. The exclusion
of S containing T is precisely the containment exception. -/
theorem largerPaid (hm : Meet S.rect T.rect) (lt : T.size < S.size)
    (ne : ¬ Contains S.rect T.rect) :
    2 ≤ halfCost S T + halfCost T S := by
  rcases unequalCases hm with h|h|⟨d,ha⟩
  · have p : 2 ≤ cornerPart S T := by
      unfold cornerPart
      rw [if_neg (by omega),if_pos lt,oneBit h]
      decide
    unfold halfCost
    omega
  · exact False.elim (ne h)
  · by_cases hc : Cross d S.rect T.rect
    · exact byProper hc (Or.inl lt)
    by_cases hf : 16*T.size ≤ S.size
    · obtain ⟨e,he⟩ := ha
      by_cases ho : Omitted d T.rect S.base S.mark
      · have := byFarMark ho lt hf (markFromOmission he ho)
        omega
      · have := byEligible (S := T) (T := S) ⟨d,e,⟨he,ho⟩,Or.inl lt,Or.inl hf⟩
        omega
    · have p : 2 ≤ cornerPart T S := by
        unfold cornerPart
        rw [if_neg (by omega),if_neg (by omega),oneBit (And.intro (Nat.lt_of_not_ge hf)
          (nonproperDiagonal ha hc))]
        decide
      unfold halfCost
      omega

private theorem tiedVerticalPaid (eq : S.size = T.size) (hs : S.slot = T.slot)
    (ho : S.cell ≤ T.cell) (hc : Cross true S.rect T.rect) :
    2 ≤ halfCost S T + halfCost T S := by
  by_cases ht : T.sign = true
  · have hp : S.sign = true := by
      unfold Placed.slot at hs
      rw [if_pos ht] at hs
      split at hs
      · assumption
      · omega
    exact byProper hc (Or.inr ⟨eq,hp.symm,fun _ => ht⟩)
  · rw [Nat.add_comm]
    have hf : T.sign = false := Bool.eq_false_iff.mpr ht
    exact byProper (crossReverse hc) (Or.inr ⟨eq.symm,hf.symm,fun h => False.elim (ht h)⟩)

/-- The tie rule charges only a negative horizontal source when signs differ. -/
theorem equalPaid (hm : Meet S.rect T.rect) (eq : S.size = T.size) (h : OrderAtTie S T) :
    2 ≤ halfCost S T + halfCost T S := by
  rcases equalCases hm with hc|hc|hc
  · have := cornerSplit hc
    unfold halfCost cornerPart
    rw [if_pos eq,if_pos eq.symm]
    omega
  · exact tiedVerticalPaid eq h.1 (h.2.1 hc) hc
  · rw [Nat.add_comm]
    exact tiedVerticalPaid eq.symm h.1.symm (h.2.2 (crossReverse hc)) (crossReverse hc)

/-- Every nonexempt overlapping edge receives a budget of at least two
half units. Slot overlap is needed only to justify the hypotheses on tie
order and on containment. -/
theorem pairPaid (hm : Meet S.rect T.rect)
    (ord : S.size = T.size → OrderAtTie S T)
    (n₁ : T.size < S.size → ¬ Contains S.rect T.rect)
    (n₂ : S.size < T.size → ¬ Contains T.rect S.rect) :
    2 ≤ halfCost S T + halfCost T S := by
  rcases Nat.lt_trichotomy S.size T.size with lt|eq|lt
  · rw [Nat.add_comm]
    exact largerPaid hm.symm lt (n₂ lt)
  · exact equalPaid hm eq (ord eq)
  · exact largerPaid hm lt (n₁ lt)

/-- Trimming the two entry budgets in either fixed ordering of the indices
gives an exact split of one edge. -/
theorem trim {a b : Nat} (paid : 2 ≤ a+b) :
    min 2 a ≤ a ∧ 2 - min 2 a ≤ b ∧ min 2 a + (2 - min 2 a) = 2 := by omega

end
end ColoringRectangles.Geometry

namespace ColoringRectangles.Geometry
noncomputable section
open Classical

/-- The assigned slot interval starts at this integer coordinate. -/
def Placed.start (S : Placed) : Int := S.slot * S.size

def Overlap (S T : Placed) : Prop :=
  S.start < T.start + T.size ∧ T.start < S.start + S.size

/-- For overlapping dyadic nodes, strict interval inclusion agrees with
strict length order. This is the exact exception predicate on that domain. -/
def ActivePair (S T : Placed) : Prop :=
  Meet S.rect T.rect ∧ Overlap S T ∧
  (T.size < S.size → ¬ Contains S.rect T.rect) ∧
  (S.size < T.size → ¬ Contains T.rect S.rect)

def Placed.labelled (S : Placed) (l : Nat) : Prop :=
  0 < S.size ∧ S.cell = ((l / S.size : Nat) : Int)

variable {S T : Placed}

theorem ActivePair.symm (h : ActivePair S T) : ActivePair T S :=
  ⟨h.1.symm,⟨h.2.1.2,h.2.1.1⟩,h.2.2.2,h.2.2.1⟩

theorem sameSlot (ov : Overlap S T) (eq : S.size = T.size) :
    S.slot = T.slot := by
  have hw : 0 ≤ (T.size : Int) := by omega
  unfold Overlap Placed.start at ov
  rw [eq] at ov
  by_cases h : S.slot < T.slot
  · have := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) hw
    rw [Int.add_mul, Int.one_mul] at this
    omega
  by_cases h' : T.slot < S.slot
  · have := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h') hw
    rw [Int.add_mul,Int.one_mul] at this
    omega
  omega

private theorem cellOrder {a b : Nat} (ha : S.labelled a) (hb : T.labelled b)
    (eq : S.size = T.size) (lt : a < b) : S.cell ≤ T.cell := by
  rw [ha.2,hb.2,eq,Int.ofNat_le]
  apply (Nat.le_div_iff_mul_le hb.1).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_lt lt)

theorem orderedPaid {a b : Nat} (h : ActivePair S T)
    (ha : S.labelled a) (hb : T.labelled b)
    (hab : Cross true S.rect T.rect → a < b)
    (hba : Cross true T.rect S.rect → b < a) :
    2 ≤ halfCost S T + halfCost T S :=
  pairPaid h.1 (fun eq =>
    ⟨sameSlot h.2.1 eq, fun hc => cellOrder ha hb eq (hab hc),
      fun hc => cellOrder hb ha eq.symm (hba hc)⟩) h.2.2.1 h.2.2.2

/-- The index tie-break makes the split consistent when an unordered
edge is accessed from either endpoint. Ineligible pairs receive zero. -/
def charge (i j : Nat) (S T : Placed) : Nat :=
  if ActivePair S T then
    if i < j then min 2 (halfCost S T) else 2 - min 2 (halfCost T S)
  else 0

theorem inactiveZero (i j : Nat) (h : ¬ ActivePair S T) : charge i j S T = 0 :=
  if_neg h

theorem chargeBound (i j : Nat) {a b : Nat} (ha : S.labelled a) (hb : T.labelled b)
    (hab : Cross true S.rect T.rect → a < b)
    (hba : Cross true T.rect S.rect → b < a) :
    charge i j S T ≤ halfCost S T := by
  by_cases h : ActivePair S T
  · have p := orderedPaid h.symm hb ha hba hab
    unfold charge
    rw [if_pos h]
    split <;> omega
  · rw [inactiveZero _ _ h]
    exact Nat.zero_le _

/-- One exact unit, measured in halves, for every nonexempt edge with
overlapping assignments. -/
theorem exactSplit {i j : Nat} (hij : i ≠ j) (h : ActivePair S T) :
    charge i j S T + charge j i T S = 2 := by
  unfold charge
  rw [if_pos h, if_pos h.symm]
  split <;> split <;> omega

end
end ColoringRectangles.Geometry

namespace ColoringRectangles.Geometry
variable {S T : Placed}

/-- An equal-slot group can obtain the ordering hypotheses from strict
crossing order of the unscaled labels. -/
theorem orderAtTieOfLabels {a b : Nat} (eq : S.size = T.size) (ov : Overlap S T)
    (ha : S.labelled a) (hb : T.labelled b)
    (hab : Cross true S.rect T.rect → a < b)
    (hba : Cross true T.rect S.rect → b < a) : OrderAtTie S T :=
  ⟨sameSlot ov eq, fun hc => cellOrder ha hb eq (hab hc),
    fun hc => cellOrder hb ha eq.symm (hba hc)⟩

/-- Alignment is enough for nested intervals. Any common integer
multiple of the shorter length works, in particular every dyadic ratio. -/
theorem slotNested (ov : Overlap S T) {u : Nat} (ratio : S.size = u*T.size) :
    S.start ≤ T.start ∧ T.start + T.size ≤ S.start + S.size := by
  have hw : 0 ≤ (T.size : Int) := by omega
  have hs : S.start = (S.slot*(u:Int))*T.size := by
    unfold Placed.start
    rw [ratio,Int.natCast_mul,Int.mul_assoc]
  have hu : S.start + S.size = (S.slot*(u:Int) + u)*T.size := by
    rw [hs,ratio,Int.natCast_mul,Int.add_mul]
  have ht : T.start + T.size = (T.slot+1)*T.size := by
    unfold Placed.start
    rw [Int.add_mul,Int.one_mul]
  have hl : S.slot*(u:Int) ≤ T.slot := by
    by_cases h : S.slot*(u:Int) ≤ T.slot
    · exact h
    · have le := Int.mul_le_mul_of_nonneg_right
        (show T.slot+1 ≤ S.slot*(u:Int) by omega) hw
      rw [← ht,← hs] at le
      exact False.elim (Int.not_le_of_gt ov.1 le)
  have hr : T.slot+1 ≤ S.slot*(u:Int) + u := by
    by_cases h : T.slot+1 ≤ S.slot*(u:Int) + u
    · exact h
    · have le := Int.mul_le_mul_of_nonneg_right
        (show S.slot*(u:Int) + u ≤ T.slot by omega) hw
      rw [← hu] at le
      exact False.elim (Int.not_le_of_gt ov.2 le)
  rw [hu,ht,hs]
  exact ⟨Int.mul_le_mul_of_nonneg_right hl hw,Int.mul_le_mul_of_nonneg_right hr hw⟩

end ColoringRectangles.Geometry
