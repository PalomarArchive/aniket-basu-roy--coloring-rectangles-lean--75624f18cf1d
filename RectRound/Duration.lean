module

public import RectRound.PhaseScale
public import RectRound.Geometry
public import RectRound.Grundy

@[expose] public section

/-!
# Duration of a rational fractional schedule

Loads are rates multiplied by phase lengths. A vertex used in phase j
is covered at every height in every phase i ≤ j. We need only this
consequence of the unfinished-set condition, and at most one unit of
total load at any vertex.

At a height meeting a vertex used in the last phase, consider only the
finite set of left endpoints. Whenever two closed intervals intersect,
the larger left endpoint witnesses it. Thus interval components can be
handled directly as contiguous blocks on this set, including singleton
blocks and intervals of zero length.
-/

open Finset ColoringRectangles Compression
open scoped Classical
namespace RectRound
variable {n p : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)

namespace Slice

private theorem pointDepth (x y : α) :
    (univ.filter fun v => (R v).atPoint x y).card ≤ depth (points R) univ := by
  let A := univ.filter fun v => (R v).atPoint x y
  by_cases hA : A.Nonempty
  · letI : Nonempty A := by
      obtain ⟨v,hv⟩ := hA
      exact ⟨⟨v,hv⟩⟩
    obtain ⟨j,hj⟩ := clique_point R (fun v : A => v.val) (fun v u _ =>
      ⟨x,y,(mem_filter.mp v.property).2,(mem_filter.mp u.property).2⟩)
    have sub : A ⊆ univ ∩ points R j := fun v hv =>
      mem_inter.mpr ⟨mem_univ v,hj ⟨v,hv⟩⟩
    exact (card_le_card sub).trans (size_le (points R) univ j)
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _

private noncomputable def N (y : α) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => ∃ x, (R v).atPoint x y ∧ (R u).atPoint x y

private theorem move (y : α) (p u v q : Fin n) (hpq : p ∈ N R y q) (huv : u ∈ N R y v)
    (hup : (R u).left ≤ (R p).left) (hqv : (R q).left ≤ (R v).left) : u ∈ N R y q := by
  obtain ⟨a,hq,hp⟩ := (mem_filter.mp hpq).2
  obtain ⟨b,hv,hu⟩ := (mem_filter.mp huv).2
  exact mem_filter.mpr ⟨mem_univ _,max (R q).left (R u).left,
    ⟨⟨le_max_left _ _,max_le (R q).widthOK ((hup.trans hp.1.1).trans hq.1.2)⟩,hq.2⟩,
    ⟨⟨le_max_right _ _,max_le ((hqv.trans hv.1.1).trans hu.1.2) (R u).widthOK⟩,hu.2⟩⟩

private theorem labelBound (y : α) (v₀ : Fin n) (M m : ℕ) (L : Fin n → Finset ℕ)
    (hL : ∀ v, (L v).card ≤ M)
    (ho : ∀ k < m, ∃ u ∈ N R y v₀, k ∈ L u)
    (he : ∀ v, (R v).bottom ≤ y ∧ y ≤ (R v).top →
      ∀ k ∈ L v, ∀ t < k, ∃ u ∈ N R y v, t ∈ L u) :
    (m : ℝ) ≤ (3 + 2 * Real.sqrt 2) * ((depth (points R) univ * M : ℕ) : ℝ) := by
  let S := univ.image fun v => (R v).left
  let C := fun (k : ℕ) (x : α) => ∃ v, (R v).atPoint x y ∧ k ∈ L v
  have hs (v : Fin n) : (R v).left ∈ S := mem_image.mpr ⟨v,mem_univ _,rfl⟩
  apply grundy_bound S C m (depth (points R) univ * M)
  · intro j hj
    obtain ⟨u,hu,hju⟩ := ho j hj
    obtain ⟨_,_,hy⟩ := (mem_filter.mp hu).2
    exact ⟨_,hs u,u,⟨⟨le_rfl,(R u).widthOK⟩,hy.2⟩,hju⟩
  · rintro j _ x _ ⟨v,hv,hjv⟩ i hi
    obtain ⟨u,hu,hiu⟩ := he v hv.2 j hjv i hi
    obtain ⟨a,hva,hua⟩ := (mem_filter.mp hu).2
    let b := max (R v).left (R u).left
    have hb : b ∈ S := by
      rcases le_total (R v).left (R u).left with h|h
      · simpa only [b, max_eq_right h] using hs u
      · simpa only [b, max_eq_left h] using hs v
    have hba : b ≤ a := max_le hva.1.1 hua.1.1
    refine ⟨b,hb,⟨u,⟨⟨le_max_right _ _,hba.trans hua.1.2⟩,hua.2⟩,hiu⟩,?_⟩
    intro z _ hl hr
    exact ⟨v,⟨⟨(le_min hv.1.1 (le_max_left _ _)).trans hl,
      hr.trans (max_le hv.1.2 (hba.trans hva.1.2))⟩, hv.2⟩,hjv⟩
  · intro x _
    let A := univ.filter fun v => (R v).atPoint x y
    have sub : ((range m).filter fun k => C k x) ⊆ A.biUnion L := by
      intro k hk
      obtain ⟨v,hv,hkv⟩ := (mem_filter.mp hk).2
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hkv⟩
    calc
      _ ≤ (A.biUnion L).card := card_le_card sub
      _ ≤ ∑ v ∈ A, (L v).card := card_biUnion_le
      _ ≤ ∑ _ ∈ A, M := sum_le_sum fun v _ => hL v
      _ = A.card * M := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (pointDepth R x y)

end Slice

/-- Duration lemma. In an actual schedule, `load i v` is `Δ i` times the
rate of vertex v in phase i. Initial empty schedules are allowed. -/
theorem duration_bound (Δ : Fin p → ℚ) (load : Fin p → Fin n → ℚ)
    (hd : ∀ i, 0 < Δ i) (hn : ∀ i v, 0 ≤ load i v) (ht : ∀ v, ∑ i, load i v ≤ 1)
    (hp : ∀ i, ∃ v, 0 < load i v)
    (hc : ∀ i j, i ≤ j → ∀ v, 0 < load j v → ∀ y,
      (R v).bottom ≤ y ∧ y ≤ (R v).top →
      Δ i ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y)
        then load i u else 0) :
    ((∑ i, Δ i : ℚ) : ℝ) ≤ (3 + 2 * Real.sqrt 2) * (depth (points R) univ : ℝ) := by
  cases p with
  | zero =>
    rw [sum_of_isEmpty,Rat.cast_zero]
    positivity
  | succ p =>
    obtain ⟨v₀,h₀⟩ := hp (Fin.last p)
    let y := (R v₀).bottom
    let P := fun v => (R v).bottom ≤ y ∧ y ≤ (R v).top
    have hcover (i j : Fin (p+1)) (hij : i ≤ j) (v : Fin n) (hv : 0 < load j v)
        (hy : P v) : Δ i ≤ ∑ u ∈ Slice.N R y v, load i u := by
      rw [Slice.N,sum_filter]
      exact hc i j hij v hv y hy
    obtain ⟨M,m,hM,hm,L,hL,ho,he⟩ := Slice.rational_assign
      (fun v => (R v).left) (Slice.N R y) (Slice.move R y)
      Δ load hd hn ht (Fin.last p) Fin.le_last v₀ h₀ P ⟨le_rfl,(R v₀).heightOK⟩ hcover
    have h := Slice.labelBound R y v₀ M m L hL ho he
    rw [hm,Nat.cast_mul,← mul_assoc] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast hM)

end RectRound
