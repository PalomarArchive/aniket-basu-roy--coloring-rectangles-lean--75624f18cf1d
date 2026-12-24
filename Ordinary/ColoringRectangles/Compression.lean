module

public import ColoringRectangles.Layer

@[expose] public section

/-!
# Coordinate compression for closed rectangles

The two coordinates can take values in any total preorder. The argument
needs neither decidable comparison nor antisymmetry. A coordinate's rank
is the number of lower endpoints at or below it, with multiplicity. This
map is monotone on *all* points and reflects comparison when the argument
on the left is a lower endpoint. These are exactly the comparisons needed
to preserve the intersection graph of closed rectangles, even at ties.
-/
namespace ColoringRectangles.Compression
universe u

structure Rect (α : Type u) [LE α] where
  left : α
  right : α
  bottom : α
  top : α
  widthOK : left ≤ right
  heightOK : bottom ≤ top

variable {α : Type u} [LE α] {n w : Nat}

def Rect.atPoint (A : Rect α) (x y : α) : Prop :=
  (A.left ≤ x ∧ x ≤ A.right) ∧ (A.bottom ≤ y ∧ y ≤ A.top)

def Rect.meets (A B : Rect α) : Prop :=
  ∃ x y, A.atPoint x y ∧ B.atPoint x y

/-- Clique number at most w. Distinct indices remain different vertices
when some of the rectangles are identical. -/
def CliqueAtMost (R : Fin n → Rect α) (w : Nat) : Prop :=
  ¬∃ f : Fin (w+1) → Fin n, (∀ a b, f a = f b → a = b) ∧
    ∀ a b, a ≠ b → (R (f a)).meets (R (f b))

open Classical
noncomputable section

def rank : List α → α → Nat
  | [], _ => 0
  | a :: l, x => (if a ≤ x then 1 else 0) + rank l x

variable (trans : ∀ ⦃a b c : α⦄, a ≤ b → b ≤ c → a ≤ c)
  (total : ∀ a b : α, a ≤ b ∨ b ≤ a)
  {l : List α} {x y : α}

include trans in
theorem monotone (l : List α) (xy : x ≤ y) : rank l x ≤ rank l y := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    rw [rank,rank]
    refine Nat.add_le_add ?_ ih
    by_cases ax : a ≤ x
    · rw [if_pos ax,if_pos (trans ax xy)]
      exact Nat.le_refl 1
    · rw [if_neg ax]
      exact Nat.zero_le _

include trans total in
theorem reflects (hx : x ∈ l) (le : rank l x ≤ rank l y) : x ≤ y := by
  by_cases xy : x ≤ y
  · exact xy
  have yx := (total x y).resolve_left xy
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [rank,rank] at le
    rcases List.mem_cons.mp hx with he|hm
    · subst a
      have xx' := (total x x).elim id id
      rw [if_pos xx',if_neg xy] at le
      have := monotone trans l yx
      omega
    · apply ih hm
      by_cases ay : a ≤ y
      · rw [if_pos ay,if_pos (trans ay yx)] at le
        omega
      · rw [if_neg ay] at le
        omega

def X (R : Fin n → Rect α) := List.ofFn fun i => (R i).left
def Y (R : Fin n → Rect α) := List.ofFn fun i => (R i).bottom

include trans in
def compress (R : Fin n → Rect α) (i : Fin n) : Layer.Rect where
  left := rank (X R) (R i).left
  right := rank (X R) (R i).right
  bottom := rank (Y R) (R i).bottom
  top := rank (Y R) (R i).top
  widthOK := monotone trans _ (R i).widthOK
  heightOK := monotone trans _ (R i).heightOK

theorem forward {R : Fin n → Rect α} {i : Fin n} (atR : (R i).atPoint x y) :
    (compress trans R i).atPoint (rank (X R) x) (rank (Y R) y) :=
  ⟨⟨monotone trans _ atR.1.1,monotone trans _ atR.1.2⟩,
    monotone trans _ atR.2.1,monotone trans _ atR.2.2⟩

include total in
theorem interval {a b c d : α} (ab : a ≤ b) (cd : c ≤ d)
    (ad : a ≤ d) (cb : c ≤ b) :
    ∃ x, (a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d) := by
  rcases total a c with ac|ca
  · exact ⟨c,⟨ac,cb⟩,(total c c).elim id id,cd⟩
  · exact ⟨a,⟨(total a a).elim id id,ab⟩,ca,ad⟩

include total in
theorem backward {R : Fin n → Rect α} {i j : Fin n} {u v : Nat}
    (hi : (compress trans R i).atPoint u v) (hj : (compress trans R j).atPoint u v) :
    (R i).meets (R j) := by
  have xi (k : Fin n) : (R k).left ∈ X R := List.mem_ofFn.mpr ⟨k,rfl⟩
  have yi (k : Fin n) : (R k).bottom ∈ Y R := List.mem_ofFn.mpr ⟨k,rfl⟩
  obtain ⟨x,hix,hjx⟩ := interval total (R i).widthOK (R j).widthOK
    (reflects trans total (xi i) (Nat.le_trans hi.1.1 hj.1.2))
    (reflects trans total (xi j) (Nat.le_trans hj.1.1 hi.1.2))
  obtain ⟨y,hiy,hjy⟩ := interval total (R i).heightOK (R j).heightOK
    (reflects trans total (yi i) (Nat.le_trans hi.2.1 hj.2.2))
    (reflects trans total (yi j) (Nat.le_trans hj.2.1 hi.2.2))
  exact ⟨x,y,⟨hix,hiy⟩,hjx,hjy⟩

include total in
/-- The closed intersection graph is exactly preserved. -/
theorem graph (R : Fin n → Rect α) (i j : Fin n) :
    (R i).meets (R j) ↔
    ∃ u v, (compress trans R i).atPoint u v ∧ (compress trans R j).atPoint u v := by
  constructor
  · rintro ⟨x,y,hi,hj⟩
    exact ⟨_,_,forward trans hi,forward trans hj⟩
  · rintro ⟨u,v,hi,hj⟩
    exact backward trans total hi hj

include total in
/-- A point of excessive depth would supply a forbidden clique back in
the original representation. No Helly assertion is needed for this step. -/
theorem depth {R : Fin n → Rect α} (hw : CliqueAtMost R w) :
    Layer.DepthAtMost (compress trans R) w := by
  intro u v f all
  apply Classical.byContradiction
  intro no
  apply hw
  exact ⟨f,fun a b eq => Classical.byContradiction (fun h => no ⟨a,b,h,eq⟩),
    fun a b _ => backward trans total (all a) (all b)⟩

include trans total in
private theorem maximum (f : Fin (w+1) → α) : ∃ a, ∀ b, f b ≤ f a := by
  induction w with
  | zero =>
    refine ⟨0,fun b => ?_⟩
    have hb : b = 0 := by omega
    rw [hb]
    exact (total _ _).elim id id
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih (fun i => f i.succ)
    rcases total (f 0) (f k.succ) with lo|hi
    · refine ⟨k.succ,fun b => ?_⟩
      cases b using Fin.cases with
      | zero => exact lo
      | succ i => exact hk i
    · refine ⟨0,fun b => ?_⟩
      cases b using Fin.cases with
      | zero => exact (total _ _).elim id id
      | succ i => exact trans (hk i) hi

include trans total in
/-- The finite Helly property in the original coordinate type. The
nonempty pairwise intersecting subfamily has a common point, obtained
by taking the largest left and largest bottom coordinates independently. -/
theorem helly (A : Fin (w+1) → Rect α)
    (pair : ∀ a b, a ≠ b → (A a).meets (A b)) :
    ∃ x y, ∀ a, (A a).atPoint x y := by
  obtain ⟨i,hi⟩ := maximum trans total (fun a => (A a).left)
  obtain ⟨j,hj⟩ := maximum trans total (fun a => (A a).bottom)
  refine ⟨(A i).left,(A j).bottom,fun a => ⟨⟨hi a,?_⟩,hj a,?_⟩⟩
  · by_cases eq : i = a
    · rw [eq]; exact (A a).widthOK
    obtain ⟨_,_,li,ra⟩ := pair i a eq
    exact trans li.1.1 ra.1.2
  · by_cases eq : j = a
    · rw [eq]; exact (A a).heightOK
    obtain ⟨_,_,bj,ta⟩ := pair j a eq
    exact trans bj.2.1 ta.2.2

include total in
/-- The clique-number and compressed depth bounds agree in both directions. -/
theorem depth_iff {R : Fin n → Rect α} :
    Layer.DepthAtMost (compress trans R) w ↔ CliqueAtMost R w := by
  refine ⟨?_,depth trans total⟩
  rintro bound ⟨f,inj,pair⟩
  obtain ⟨x,y,common⟩ := helly trans total (fun a => R (f a)) pair
  obtain ⟨a,b,ne,same⟩ := bound _ _ f (fun a => forward trans (common a))
  exact ne (inj a b same)

/-- Transfer an integer-grid depth theorem to the clique-number statement
for closed rectangles over any totally preordered coordinate type.
Segments, points, boundary contact and repeated rectangles are allowed. -/
theorem transfer
    (color : ∀ {n w : Nat} (R : Fin n → Layer.Rect), Layer.DepthAtMost R w →
      ∃ c : Fin n → Fin (59468570*w / 5963),
        ∀ i j x y, (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j)
    (trans : ∀ ⦃a b c : α⦄, a ≤ b → b ≤ c → a ≤ c)
    (total : ∀ a b : α, a ≤ b ∨ b ≤ a)
    (R : Fin n → Rect α) (hw : CliqueAtMost R w) :
    ∃ c : Fin n → Fin (59468570*w / 5963),
      ∀ i j x y, (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j := by
  obtain ⟨c,proper⟩ := color _ (depth trans total hw)
  exact ⟨c, fun i j x y hi hj => proper i j _ _ (forward trans hi) (forward trans hj)⟩

end
end ColoringRectangles.Compression

