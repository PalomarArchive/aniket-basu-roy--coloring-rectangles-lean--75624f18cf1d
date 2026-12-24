module

public import RectRound.Feasible

@[expose] public section

/-!
# A finite incidence matrix for the rate linear program

A slice is tested at the bottom of its owner and immediately above each
top within its vertical range. The latter tests use comparisons alone.
A new bottom can only increase the load. A top can decrease it only
strictly after that endpoint, because the rectangles are closed.

There are at most |U|(n+1) lower rows and n² point rows. The reduction
from these finite tests to continuous feasibility works in every linear
order. Density is needed in the reverse direction to realize the symbolic
tests, and is available in particular for rational coordinates.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
namespace RectRound.LP
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

/-- Horizontal overlap at a slice of the owner i. -/
def horizontal (i j : Fin n) : Prop :=
  (R i).left ≤ (R j).right ∧ (R j).left ≤ (R i).right

local instance horDec (i j : Fin n) : Decidable (horizontal R i j) := by
  unfold horizontal; infer_instance

def row (i : Fin n) (y : α) : Vertices n :=
  univ.filter fun j => horizontal R i j ∧ (R j).bottom ≤ y ∧ y ≤ (R j).top

def above (i : Fin n) (t : α) : Vertices n :=
  univ.filter fun j => horizontal R i j ∧ (R j).bottom ≤ t ∧ t < (R j).top

def cuts (i : Fin n) : Vertices n :=
  univ.filter fun j => (R i).bottom ≤ (R j).top ∧ (R j).top < (R i).top

def lowRows (U : Vertices n) : Finset (Vertices n) :=
  U.biUnion fun i => insert (row R i (R i).bottom)
    ((cuts R i).image fun j => above R i (R j).top)

def highRows : Finset (Vertices n) :=
  univ.image (points R)

theorem lowRows_card (U : Vertices n) : (lowRows R U).card ≤ U.card * (n+1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans
    (by simpa using (cuts R i).card_le_univ)) _)

theorem highRows_card : (highRows R).card ≤ n * n :=
  card_image_le.trans (by simp)

structure FiniteRates (U : Vertices n) (w : Fin n → ℚ) : Prop where
  nn : ∀ i, 0 ≤ w i
  small : ∀ i, w i ≤ 1
  zero : ∀ i ∉ minimal R U, w i = 0
  cover : ∀ A ∈ lowRows R U, 1 ≤ ∑ j ∈ A, w j
  point : ∀ A ∈ highRows R, (∑ j ∈ A, w j) ≤ 2

private theorem row_eq (i : Fin n) (y : α) (hy : (R i).bottom ≤ y ∧ y ≤ (R i).top)
    (w : Fin n → ℚ) : ∑ j ∈ row R i y, w j =
      ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0 := by
  rw [row,sum_filter]
  apply sum_congr rfl
  intro j _
  have e : (horizontal R i j ∧ (R j).bottom ≤ y ∧ y ≤ (R j).top) ↔
      ∃ x, (R i).atPoint x y ∧ (R j).atPoint x y := by
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨max (R i).left (R j).left,
        ⟨⟨le_max_left _ _,max_le (R i).widthOK b⟩,hy⟩,
        ⟨le_max_right _ _,max_le a (R j).widthOK⟩,c⟩
    · rintro ⟨_,hi,hj⟩
      exact ⟨⟨hi.1.1.trans hj.1.2,hj.1.1.trans hi.1.2⟩,hj.2⟩
  simp only [e]

/-- The last prior exit, if any, gives a finite test contained in the slice. -/
private theorem lower (U : Vertices n) (i : Fin n) (hi : i ∈ U) (y : α)
    (hy : (R i).bottom ≤ y ∧ y ≤ (R i).top) :
    ∃ A ∈ lowRows R U, A ⊆ row R i y := by
  let B := univ.filter fun j => (R i).bottom ≤ (R j).top ∧ (R j).top < y
  by_cases h : B.Nonempty
  · obtain ⟨j,hj,hmax⟩ := B.exists_max_image (fun j => (R j).top) h
    obtain ⟨hl,hr⟩ := (mem_filter.mp hj).2
    have cut : j ∈ cuts R i := mem_filter.mpr ⟨mem_univ _,hl,hr.trans_le hy.2⟩
    refine ⟨above R i (R j).top, mem_biUnion.mpr ⟨i,hi,
      mem_insert_of_mem (mem_image.mpr ⟨j,cut,rfl⟩)⟩,?_⟩
    intro k hk
    obtain ⟨hx,a,b⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,hx,a.trans hr.le,le_of_not_gt fun bad =>
      (not_le_of_gt b) (hmax k (mem_filter.mpr ⟨mem_univ _,hl.trans b.le,bad⟩))⟩
  · refine ⟨row R i (R i).bottom,mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩,?_⟩
    intro k hk
    obtain ⟨hx,a,b⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,hx,a.trans hy.1,le_of_not_gt fun bad =>
      h ⟨k,mem_filter.mpr ⟨mem_univ _,b,bad⟩⟩⟩

theorem FiniteRates.feasible {R : Fin n → Rect α} {U : Vertices n} {w : Fin n → ℚ}
    (h : FiniteRates R U w) : Feasible R U w := by
  refine ⟨h.nn,h.small,fun i hp => Classical.byContradiction fun hn => hp.ne' (h.zero i hn),?_,?_⟩
  · intro i hi y hy
    obtain ⟨A,hA,sub⟩ := lower R U i hi y hy
    rw [←row_eq R i y hy w]
    exact (h.cover A hA).trans (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => h.nn j)
  · intro x y
    let A := univ.filter fun j => (R j).atPoint x y
    rw [← sum_filter]
    by_cases ha : A.Nonempty
    · letI : Nonempty A := by
        obtain ⟨i,hi⟩ := ha
        exact ⟨⟨i,hi⟩⟩
      obtain ⟨p,hp⟩ := clique_point R (fun j : A => j.val) (fun i j _ =>
        ⟨x,y,(mem_filter.mp i.property).2,(mem_filter.mp j.property).2⟩)
      have sub : A ⊆ points R p := fun j hj => hp ⟨j,hj⟩
      exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => h.nn i).trans
        (h.point _ (mem_image.mpr ⟨p,mem_univ _,rfl⟩))
    · change (∑ j ∈ A, w j) ≤ 2
      simp [not_nonempty_iff_eq_empty.mp ha]

/-- In a dense order, choose a height above t before any new bottom. -/
private theorem upper [DenselyOrdered α] (i : Fin n) (t : α)
    (ht : (R i).bottom ≤ t ∧ t < (R i).top) :
    ∃ y, ((R i).bottom ≤ y ∧ y ≤ (R i).top) ∧ row R i y ⊆ above R i t := by
  let B := insert (R i).top ((univ.image fun j => (R j).bottom).filter fun b => t < b)
  obtain ⟨b,hb,hmin⟩ := B.exists_min_image id ⟨_,mem_insert_self _ _⟩
  have htb : t < b := by
    rcases mem_insert.mp hb with rfl|hb
    · exact ht.2
    · exact (mem_filter.mp hb).2
  obtain ⟨y,hl,hr⟩ := exists_between htb
  refine ⟨y,⟨ht.1.trans hl.le,hr.le.trans (hmin _ (mem_insert_self _ _))⟩,?_⟩
  intro j hj
  obtain ⟨hx,a,c⟩ := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,hx,le_of_not_gt fun bad => ?_,hl.trans_le c⟩
  exact (not_le_of_gt hr) ((hmin (R j).bottom (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,bad⟩))).trans a)

theorem finite_iff [DenselyOrdered α] (U : Vertices n) (w : Fin n → ℚ) :
    FiniteRates R U w ↔ Feasible R U w := by
  refine ⟨FiniteRates.feasible,?_⟩
  intro h
  refine ⟨h.nn,h.small,?_,?_,?_⟩
  · intro i hi
    exact le_antisymm (le_of_not_gt fun hp => hi (h.supp i hp)) (h.nn i)
  · intro A hA
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hA
    have hrow (y : α) (hy : (R i).bottom ≤ y ∧ y ≤ (R i).top) :
        1 ≤ ∑ j ∈ row R i y, w j := by
      rw [row_eq R i y hy w]
      exact h.cover i hi y hy
    rcases mem_insert.mp ha with rfl|ha
    · exact hrow _ ⟨le_rfl,(R i).heightOK⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,sub⟩ := upper R i (R j).top (mem_filter.mp hj).2
      exact (hrow y hy).trans (sum_le_sum_of_subset_of_nonneg sub fun k _ _ => h.nn k)
  · intro A hA
    obtain ⟨p,_,rfl⟩ := mem_image.mp hA
    rw [points,sum_filter]
    refine le_trans ?_ (h.point (R p.1).left (R p.2).bottom)
    apply sum_le_sum
    intro i _
    by_cases hi : (R i).atPoint (R p.1).left (R p.2).bottom
    · simp only [if_pos hi,le_refl]
    · simp only [if_neg hi,le_refl]

theorem exists_finite [DenselyOrdered α] (hr : Ready R) (U : Vertices n) :
    ∃ w, FiniteRates R U w := by
  obtain ⟨w,h⟩ := exists_feasible R hr U
  exact ⟨w,(finite_iff R U w).mpr h⟩

end RectRound.LP
