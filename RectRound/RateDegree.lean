module

public import RectRound.Fraction
public import ColoringRectangles.Compression

@[expose] public section

/-!
# A tight set of horizontal marks has a light weighted neighborhood

The proof counts ordered pairs, including the diagonal, with product weights.
A mark hit is charged twice. For an edge without a mark hit, charge one
unit at each of the two endpoints of the horizontal intersection. Each
column of a rectangle can be charged at its lower and upper corner. We
count the two columns separately even when their abscissae coincide.
-/
open Finset Classical ColoringRectangles.Compression
noncomputable section
namespace RectRound.Rate

variable {n : ℕ} {α : Type} [LinearOrder α]
  (R : Fin n → Rect α) (m : Fin n → α) (w : Fin n → ℚ)

/-- A horizontal slice at the owner's chosen mark meets another rectangle. -/
def Hit (i j : Fin n) := ∃ x, (R i).atPoint x (m i) ∧ (R j).atPoint x (m i)

def Good (U : Vertices n) := ∀ i ∈ U,
  ((R i).bottom ≤ m i ∧ m i ≤ (R i).top) ∧
  (∑ j ∈ U, if Hit R m i j then w j else 0) ≤ 1

def Corner (i j : Fin n) (x y : α) :=
  (R i).atPoint x y ∧ (R j).atPoint x y ∧ ¬ Hit R m i j ∧ ¬ Hit R m j i

def Column (i j : Fin n) (x : α) :=
  (R i).meets (R j) ∧ (R j).left ≤ x ∧ x ≤ (R j).right ∧
  ¬ Hit R m i j ∧ ¬ Hit R m j i

variable {R m w} {U V : Vertices n} {i j : Fin n} {x y : α}

private theorem mark_near (good : Good R m w U) (hi : i ∈ U)
    (a : (R i).atPoint x y) (b : (R j).atPoint x y)
    (inside : (R j).bottom ≤ m i ∧ m i ≤ (R j).top) :
    Hit R m i j :=
  ⟨x, ⟨a.1, (good i hi).1⟩, b.1, inside⟩

private theorem mark_inside (good : Good R m w U) (hi : i ∈ U)
    (a : (R i).atPoint x y) (b : (R j).atPoint x y)
    (h : ¬ Hit R m i j) : ¬ ((R j).bottom ≤ m i ∧ m i ≤ (R j).top) :=
  fun g => h (mark_near good hi a b g)

private theorem opposite_up (good : Good R m w U) (hi : i ∈ U) (hj : j ∈ U)
    (e : Corner R m i j x y) (hy : m i ≤ y) : y < m j := by
  by_contra! h
  rcases le_total (m i) (m j) with e'|e'
  · exact mark_inside good hj e.2.1 e.1 e.2.2.2
      ⟨(good i hi).1.1.trans e', h.trans e.1.2.2⟩
  · exact mark_inside good hi e.1 e.2.1 e.2.2.1
      ⟨(good j hj).1.1.trans e', hy.trans e.2.1.2.2⟩

private theorem opposite_down (good : Good R m w U) (hi : i ∈ U) (hj : j ∈ U)
    (e : Corner R m i j x y) (hy : y ≤ m i) : m j < y := by
  by_contra! h
  rcases le_total (m i) (m j) with e'|e'
  · exact mark_inside good hi e.1 e.2.1 e.2.2.1
      ⟨e.2.1.2.1.trans hy, e'.trans (good j hj).1.2⟩
  · exact mark_inside good hj e.2.1 e.1 e.2.2.2
      ⟨e.1.2.1.trans h, e'.trans (good i hi).1.2⟩

/-- Among the neighbors charged at a fixed corner, choose the nearest mark.
Its own mark slice meets every neighbor in the group. -/
private theorem corner_bound (good : Good R m w U) (hi : i ∈ U)
    (nn : ∀ j, 0 ≤ w j) (sub : V ⊆ U) (x y : α) :
    (∑ j ∈ V, if Corner R m i j x y then w j else 0) ≤ 1 := by
  let S := V.filter fun j => Corner R m i j x y
  rw [← sum_filter]
  change (∑ j ∈ S, w j) ≤ 1
  have member {j} (hj : j ∈ S) : j ∈ U := sub (mem_filter.mp hj).1
  have cr {j} (hj : j ∈ S) : Corner R m i j x y := (mem_filter.mp hj).2
  by_cases hs : S.Nonempty
  · suffices ∃ k ∈ S, ∀ j ∈ S, Hit R m k j by
      obtain ⟨k,hk,p⟩ := this
      have aux := (good k (member hk)).2
      rw [← sum_filter] at aux
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr ⟨member hj,p j hj⟩) (fun j _ _ => nn j)) aux
    rcases le_total (m i) y with h|h
    · obtain ⟨k,hk,hle⟩ := S.exists_min_image m hs
      refine ⟨k,hk,fun j hj => mark_near good (member hk) (cr hk).2.1 (cr hj).2.1 ?_⟩
      exact ⟨(cr hj).2.1.2.1.trans (opposite_up good hi (member hk) (cr hk) h).le,
        (hle j hj).trans (good j (member hj)).1.2⟩
    · obtain ⟨k,hk,hle⟩ := S.exists_max_image m hs
      refine ⟨k,hk,fun j hj => mark_near good (member hk) (cr hk).2.1 (cr hj).2.1 ?_⟩
      exact ⟨(good j (member hj)).1.1.trans (hle j hj),
        (opposite_down good hi (member hk) (cr hk) h).le.trans (cr hj).2.1.2.2⟩
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact zero_le_one

private theorem column_corner (good : Good R m w U) (hj : j ∈ U)
    (hx : (R i).left ≤ x ∧ x ≤ (R i).right) (e : Column R m i j x) :
    Corner R m i j x (R i).bottom ∨ Corner R m i j x (R i).top := by
  obtain ⟨_,_,a,b⟩ := e.1
  have h := mark_inside good hj b a e.2.2.2.2
  by_cases lo : (R i).bottom ≤ m j
  · have le := (le_of_not_ge (fun z => h ⟨lo,z⟩))
    exact Or.inr ⟨⟨hx,(R i).heightOK,le_rfl⟩,
      ⟨⟨e.2.1,e.2.2.1⟩,b.2.1.trans a.2.2, le.trans (good j hj).1.2⟩, e.2.2.2⟩
  · exact Or.inl ⟨⟨hx,le_rfl,(R i).heightOK⟩,
      ⟨⟨e.2.1,e.2.2.1⟩,(good j hj).1.1.trans (le_of_not_ge lo), a.2.1.trans b.2.2⟩, e.2.2.2⟩

private theorem column_bound (good : Good R m w U) (hi : i ∈ U)
    (nn : ∀ j, 0 ≤ w j) (sub : V ⊆ U)
    (hx : (R i).left ≤ x ∧ x ≤ (R i).right) :
    (∑ j ∈ V, if Column R m i j x then w j else 0) ≤ 2 := by
  calc
    _ ≤ ∑ j ∈ V, ((if Corner R m i j x (R i).bottom then w j else 0) +
      (if Corner R m i j x (R i).top then w j else 0)) := by
      refine sum_le_sum fun j hj => ?_
      have hn := nn j
      by_cases c : Column R m i j x
      · rw [if_pos c]
        rcases column_corner good (sub hj) hx c with h|h
        · rw [if_pos h]; split <;> linarith
        · rw [if_pos h]; split <;> linarith
      · rw [if_neg c]; split <;> split <;> linarith
    _ ≤ 2 := by
      rw [sum_add_distrib]
      linarith only [corner_bound good hi nn sub x (R i).bottom,
        corner_bound good hi nn sub x (R i).top]

variable (R m) in
private def toll (i j : Fin n) : ℚ :=
  2 * (if Hit R m i j then 1 else 0) +
  (if Column R m i j (R i).left then 1 else 0) +
  (if Column R m i j (R i).right then 1 else 0)

private theorem toll_bound (good : Good R m w U) (hi : i ∈ U)
    (nn : ∀ j, 0 ≤ w j) (sub : V ⊆ U) :
    (∑ j ∈ V, toll R m i j * w j) ≤ 6 := by
  have mark : (∑ j ∈ V, if Hit R m i j then w j else 0) ≤ 1 := by
    exact (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => by split; exact nn j; exact le_rfl)).trans (good i hi).2
  simp only [toll, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib,
    ← mul_sum]
  have ll : (R i).left ≤ (R i).left ∧ (R i).left ≤ (R i).right :=
    ⟨le_rfl,(R i).widthOK⟩
  have rr : (R i).left ≤ (R i).right ∧ (R i).right ≤ (R i).right :=
    ⟨(R i).widthOK,le_rfl⟩
  linarith only [mark, column_bound good hi nn sub ll, column_bound good hi nn sub rr]

private theorem flag_nn (p : Prop) [Decidable p] :
    (0 : ℚ) ≤ (if p then 1 else 0) := by split <;> norm_num

private theorem toll_pair (R : Fin n → Rect α) (m : Fin n → α) (i j : Fin n) :
    2 * (if (R i).meets (R j) then (1 : ℚ) else 0) ≤ toll R m i j + toll R m j i := by
  have left (i j : Fin n) := flag_nn (Column R m i j (R i).left)
  have right (i j : Fin n) := flag_nn (Column R m i j (R i).right)
  have mk (i j : Fin n) := flag_nn (Hit R m i j)
  have a := left i j
  have b := left j i
  have c := right i j
  have d := right j i
  have u := mk i j
  have v := mk j i
  unfold toll
  by_cases h : (R i).meets (R j)
  · rw [if_pos h]
    by_cases h₁ : Hit R m i j
    · rw [if_pos h₁]; linarith only [a,b,c,d,v]
    by_cases h₂ : Hit R m j i
    · rw [if_pos h₂]; linarith only [a,b,c,d,u]
    obtain ⟨x,y,hi,hj⟩ := h
    have h' : (R j).meets (R i) := ⟨x,y,hj,hi⟩
    have hL : (1 : ℚ) ≤ (if Column R m i j (R i).left then 1 else 0) +
                         (if Column R m j i (R j).left then 1 else 0) := by
      rcases le_total (R j).left (R i).left with e|e
      · rw [if_pos (show Column R m i j (R i).left from
          ⟨⟨x,y,hi,hj⟩,e,hi.1.1.trans hj.1.2,h₁,h₂⟩)]
        linarith only [b]
      · rw [if_pos (show Column R m j i (R j).left from
          ⟨h',e,hj.1.1.trans hi.1.2,h₂,h₁⟩)]
        linarith only [a]
    have hR : (1 : ℚ) ≤ (if Column R m i j (R i).right then 1 else 0) +
                         (if Column R m j i (R j).right then 1 else 0) := by
      rcases le_total (R i).right (R j).right with e|e
      · rw [if_pos (show Column R m i j (R i).right from
          ⟨⟨x,y,hi,hj⟩,hj.1.1.trans hi.1.2,e,h₁,h₂⟩)]
        linarith only [d]
      · rw [if_pos (show Column R m j i (R j).right from
          ⟨h',hi.1.1.trans hj.1.2,e,h₂,h₁⟩)]
        linarith only [c]
    linarith only [hL,hR,u,v]
  · rw [if_neg h]
    linarith only [a,b,c,d,u,v]

/-- A symmetric double count with product weights. The two directed
charges must sum to at least two on each meeting pair, diagonal included. -/
theorem light_of_charges (charge : Fin n → Fin n → ℚ) {c : ℚ}
    (nn : ∀ j, 0 ≤ w j) (ne : V.Nonempty) (pos : ∀ j ∈ V, 0 < w j)
    (budget : ∀ i ∈ V, (∑ j ∈ V, charge i j * w j) ≤ c)
    (edges : ∀ i ∈ V, ∀ j ∈ V,
      2 * (if (R i).meets (R j) then (1 : ℚ) else 0) ≤ charge i j + charge j i) :
    ∃ i ∈ V, (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ c := by
  let bill (i j : Fin n) := w i * (charge i j * w j)
  have row : (∑ i ∈ V, ∑ j ∈ V, bill i j) ≤ ∑ i ∈ V, w i * c := by
    refine sum_le_sum fun i hi => ?_
    unfold bill
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (budget i hi) (nn i)
  have pairs :
      (∑ i ∈ V, 2 * (w i * (∑ j ∈ V, if (R i).meets (R j) then w j else 0))) ≤
      ∑ i ∈ V, ∑ j ∈ V, (bill i j + bill j i) := by
    refine sum_le_sum fun i hi => ?_
    simp only [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h := mul_le_mul_of_nonneg_right (edges i hi j hj) (mul_nonneg (nn i) (nn j))
    unfold bill
    by_cases e : (R i).meets (R j)
    · rw [if_pos e] at h ⊢; linarith only [h]
    · rw [if_neg e] at h ⊢; linarith only [h]
  simp only [sum_add_distrib] at pairs
  have rev : (∑ i ∈ V, ∑ j ∈ V, bill j i) ≤ ∑ i ∈ V, w i * c := by
    rw [sum_comm]
    exact row
  rw [← mul_sum] at pairs
  by_contra! h
  have bad := sum_lt_sum_of_nonempty ne fun i hi =>
    mul_lt_mul_of_pos_left (h i hi) (pos i hi)
  linarith only [bad, pairs, row, rev]

theorem light (good : Good R m w U) (nn : ∀ j, 0 ≤ w j) (sub : V ⊆ U)
    (ne : V.Nonempty) (pos : ∀ j ∈ V, 0 < w j) :
    ∃ i ∈ V, (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ 6 := by
  exact light_of_charges (toll R m) nn ne pos
    (fun _ hi => toll_bound good (sub hi) nn sub) (fun i _ j _ => toll_pair R m i j)

end RectRound.Rate
