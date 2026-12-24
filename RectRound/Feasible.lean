module

public import RectRound.Minimal
public import RectRound.Phase

@[expose] public section

/-!
# Feasibility of the minimal-rectangle linear program

Choose complementary rates only on the minimal members. Each required
horizontal slice contains one of their slices. For the point constraints,
split positive members through a point according to which side their
tight mark is on. The nearest mark on each side meets the entire group.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
noncomputable section
namespace RectRound.LP
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

private theorem cross_trans {i j k : Fin n} (a : Cross R i j) (b : Cross R j k) :
    Cross R i k :=
  ⟨b.1.trans a.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, b.2.2.2.trans a.2.2.2⟩

/-- The leftmost coordinate strictly increases down the crossing order. -/
theorem minimal_below (U : Vertices n) (i : Fin n) (hi : i ∈ U) :
    ∃ j ∈ minimal R U, j = i ∨ Cross R j i := by
  let A := U.filter fun j => j = i ∨ Cross R j i
  obtain ⟨j,hj,maxj⟩ := A.exists_max_image (fun j => (R j).left)
    ⟨i,mem_filter.mpr ⟨hi,.inl rfl⟩⟩
  obtain ⟨ju,jc⟩ := mem_filter.mp hj
  refine ⟨j,mem_filter.mpr ⟨ju,?_⟩,jc⟩
  intro k hk bad
  have ki : Cross R k i := by
    rcases jc with rfl|ji
    · exact bad
    · exact cross_trans R bad ji
  exact (not_le_of_gt bad.1) (maxj k (mem_filter.mpr ⟨hk,.inr ki⟩))

private theorem propagate (U : Vertices n) (w : Fin n → ℚ) (nn : ∀ i, 0 ≤ w i)
    (hc : ∀ j ∈ minimal R U, ∀ y, (R j).bottom ≤ y ∧ y ≤ (R j).top →
      1 ≤ ∑ k : Fin n, if (∃ x, (R j).atPoint x y ∧ (R k).atPoint x y) then w k else 0)
    (i : Fin n) (hi : i ∈ U) (y : α) (hy : (R i).bottom ≤ y ∧ y ≤ (R i).top) :
    1 ≤ ∑ k : Fin n, if (∃ x, (R i).atPoint x y ∧ (R k).atPoint x y) then w k else 0 := by
  obtain ⟨j,hj,rfl|h⟩ := minimal_below R U i hi
  · exact hc _ hj y hy
  have hjy := hc j hj y ⟨h.2.2.1.le.trans hy.1,hy.2.trans h.2.2.2.le⟩
  refine hjy.trans (sum_le_sum fun k _ => ?_)
  split
  · next e =>
      obtain ⟨x,hx,hk⟩ := e
      rw [if_pos (show ∃ x, (R i).atPoint x y ∧ (R k).atPoint x y from
        ⟨x,⟨⟨h.1.le.trans hx.1.1,hx.1.2.trans h.2.1.le⟩,hy⟩,hk⟩)]
  · split
    · exact nn k
    · exact le_rfl

variable {R} {T : Vertices n} {w : Fin n → ℚ}

private theorem positive_marks
    (supp : ∀ i, 0 < w i → i ∈ T)
    (tight : ∀ i ∈ T, 0 < w i → ∃ y, (R i).bottom ≤ y ∧ y ≤ (R i).top ∧
      (∑ j ∈ T, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ≤ 1) :
    ∃ m : Fin n → α, ∀ i, 0 < w i → (R i).bottom ≤ m i ∧ m i ≤ (R i).top ∧
      (∑ j ∈ T, if (∃ x, (R i).atPoint x (m i) ∧ (R j).atPoint x (m i))
        then w j else 0) ≤ 1 := by
  suffices h : ∀ i, ∃ y, 0 < w i → (R i).bottom ≤ y ∧ y ≤ (R i).top ∧
      (∑ j ∈ T, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ≤ 1
    from Classical.axiomOfChoice h
  intro i
  by_cases hp : 0 < w i
  · obtain ⟨y,hy⟩ := tight i (supp i hp) hp
    exact ⟨y,fun _ => hy⟩
  · exact ⟨(R i).bottom,fun h => (hp h).elim⟩

private theorem mark_group (nn : ∀ i, 0 ≤ w i)
    {m : Fin n → α} {i : Fin n} (A : Vertices n) (sub : A ⊆ T)
    (tight : (∑ j ∈ T, if (∃ x, (R i).atPoint x (m i) ∧ (R j).atPoint x (m i))
        then w j else 0) ≤ 1)
    {x : α} (owner : (R i).atPoint x (m i))
    (meets : ∀ j ∈ A, (R j).atPoint x (m i)) : ∑ j ∈ A, w j ≤ 1 := by
  refine le_trans ?_ tight
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · apply sum_le_sum
    intro j hj
    rw [if_pos (show ∃ x, (R i).atPoint x (m i) ∧ (R j).atPoint x (m i)
      from ⟨x,owner,meets j hj⟩)]
  · intro j _ _
    split
    · exact nn j
    · exact le_rfl

private theorem point_bound (nn : ∀ i, 0 ≤ w i) (supp : ∀ i, 0 < w i → i ∈ T)
    (m : Fin n → α)
    (hm : ∀ i, 0 < w i → (R i).bottom ≤ m i ∧ m i ≤ (R i).top ∧
      (∑ j ∈ T, if (∃ x, (R i).atPoint x (m i) ∧ (R j).atPoint x (m i))
        then w j else 0) ≤ 1) (x y : α) :
    (∑ i : Fin n, if (R i).atPoint x y then w i else 0) ≤ 2 := by
  let A := univ.filter fun i => (R i).atPoint x y
  let B := A.filter fun i => 0 < w i
  have eq : ∑ i ∈ A, w i = ∑ i ∈ B, w i := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi h
    exact le_antisymm (le_of_not_gt fun h' => h (mem_filter.mpr ⟨hi,h'⟩)) (nn i)
  have hit {i : Fin n} (h : i ∈ B) : (R i).atPoint x y := (mem_filter.mp (mem_filter.mp h).1).2
  have pos {i : Fin n} (h : i ∈ B) : 0 < w i := (mem_filter.mp h).2
  have sub : B ⊆ T := fun i h => supp i (pos h)
  let H := fun i => y ≤ m i
  have up : (∑ i ∈ B.filter H, w i) ≤ 1 := by
    by_cases h : (B.filter H).Nonempty
    · obtain ⟨i,hi,hmin⟩ := (B.filter H).exists_min_image m h
      obtain ⟨hi',hyi⟩ := mem_filter.mp hi
      obtain ⟨a,b,c⟩ := hm i (pos hi')
      refine mark_group (m := m) (x := x) nn _ ((filter_subset _ _).trans sub)
        c ⟨(hit hi').1,a,b⟩ ?_
      intro j hj
      have hj' := (mem_filter.mp hj).1
      exact ⟨(hit hj').1,(hit hj').2.1.trans hyi,(hmin j hj).trans (hm j (pos hj')).2.1⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  have down : (∑ i ∈ B.filter (fun i => ¬H i), w i) ≤ 1 := by
    by_cases h : (B.filter (fun i => ¬H i)).Nonempty
    · obtain ⟨i,hi,hmax⟩ := (B.filter (fun i => ¬H i)).exists_max_image m h
      obtain ⟨hi',hyi⟩ := mem_filter.mp hi
      obtain ⟨a,b,c⟩ := hm i (pos hi')
      refine mark_group (m := m) (x := x) nn _ ((filter_subset _ _).trans sub)
        c ⟨(hit hi').1,a,b⟩ ?_
      intro j hj
      have hj' := (mem_filter.mp hj).1
      exact ⟨(hit hj').1,(hm j (pos hj')).1.trans (hmax j hj),
        (le_of_not_ge hyi).trans (hit hj').2.2⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  rw [← sum_filter,eq,← sum_filter_add_sum_filter_not B H]
  exact (add_le_add up down).trans_eq (by norm_num)

/-- Feasibility holds even when U is empty or the rectangles are degenerate. -/
theorem exists_feasible (R : Fin n → Rect α) (hr : Ready R) (U : Vertices n) :
    ∃ w, Feasible R U w := by
  obtain ⟨w,nn,supp,tight,hc⟩ := hr (minimal R U)
  obtain ⟨m,hm⟩ := positive_marks supp tight
  refine ⟨w,nn,?_,supp,propagate R U w nn hc,point_bound nn supp m hm⟩
  intro i
  by_cases h : 0 < w i
  · obtain ⟨a,b,c⟩ := hm i h
    have owner : (R i).atPoint (R i).left (m i) := ⟨⟨le_rfl,(R i).widthOK⟩,a,b⟩
    have bound := mark_group (m := m) nn {i} (singleton_subset_iff.mpr (supp i h)) c owner
      (by intro j hj; rw [mem_singleton.mp hj]; exact owner)
    simpa using bound
  · exact (le_of_not_gt h).trans zero_le_one

end RectRound.LP
