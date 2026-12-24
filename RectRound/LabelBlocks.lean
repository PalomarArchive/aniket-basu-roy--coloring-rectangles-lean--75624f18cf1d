module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Weighted simultaneous labeling of query neighborhoods

An index with multiplicity `w i` may carry up to `w i` labels. Every query
seeing at least m copies sees all m labels. For intervals, the hypothesis
`move` below is the two-inequality characterization of overlap, with
the left endpoint as the key. The short induction inserts one copy of a
rightmost source. The leftmost deficient query hit by that source
determines a label missing from every affected deficient query.
-/
namespace RectRound.Slice
open Finset
variable {n : ℕ} {α : Type} [LinearOrder α]

private theorem labelAux (key : Fin n → α) (N : Fin n → Finset (Fin n))
    (move : ∀ p u v q, p ∈ N q → u ∈ N v → key u ≤ key p → key q ≤ key v → u ∈ N q)
    (m : ℕ) (w : Fin n → ℕ) :
    ∃ L : Fin n → Finset ℕ, (∀ v, L v ⊆ range m) ∧ (∀ v, (L v).card ≤ w v) ∧
      ∀ v, ¬ range m ⊆ (N v).biUnion L → ∑ u ∈ N v, w u ≤ ((N v).biUnion L).card := by
  classical
  induction hwt : ∑ i, w i using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    let A := univ.filter (fun i => 0 < w i)
    by_cases he : A.Nonempty
    · obtain ⟨p,hp,hmax⟩ := A.exists_max_image key he
      have hw : 0 < w p := (mem_filter.mp hp).2
      let z := fun u => if u = p then w p - 1 else w u
      have hzw : ∀ u, z u ≤ w u := by intro u; unfold z; split <;> subst_vars <;> omega
      have diff (T : Finset (Fin n)) :
          ∑ u ∈ T, w u = ∑ u ∈ T, z u + if p ∈ T then 1 else 0 := by
        have hu (u : Fin n) : w u = z u + (if u = p then 1 else 0) := by
          unfold z; split <;> subst_vars <;> omega
        conv_lhs => arg 2; ext u; rw [hu u]
        rw [sum_add_distrib, sum_ite_eq' T p (fun _ => (1:ℕ))]
      have hdecr : ∑ i, z i < k := by
        have := diff univ
        rw [if_pos (mem_univ p)] at this
        omega
      obtain ⟨L,hsub,hsize,hall⟩ := ih _ hdecr z rfl
      let S := univ.filter fun v => p ∈ N v ∧ ¬range m ⊆ (N v).biUnion L
      by_cases hs : S.Nonempty
      · obtain ⟨q,hq,hmin⟩ := S.exists_min_image key hs
        obtain ⟨hpq,hmiss⟩ := (mem_filter.mp hq).2
        change ¬ (∀ ⦃b⦄, b ∈ range m → b ∈ (N q).biUnion L) at hmiss
        push_neg at hmiss
        obtain ⟨b,hb,hno⟩ := hmiss
        let L' := fun u => if u = p then insert b (L u) else L u
        have sub (u : Fin n) : L u ⊆ L' u := by
          unfold L'; split
          · exact subset_insert _ _
          · exact Subset.rfl
        refine ⟨L',?_,?_,?_⟩
        · intro u
          unfold L'; split
          · exact insert_subset hb (hsub u)
          · exact hsub u
        · intro u
          unfold L'
          split
          · subst u
            have hk := hsize p
            simp only [z, if_pos rfl] at hk
            exact (card_insert_le _ _).trans (by omega)
          · exact (hsize u).trans (hzw u)
        · intro v hv
          have hsub' : (N v).biUnion L ⊆ (N v).biUnion L' := by
            intro a ha
            obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
            exact mem_biUnion.mpr ⟨u,hu,sub _ hau⟩
          have hbad : ¬range m ⊆ (N v).biUnion L := fun h => hv (h.trans hsub')
          have hold := hall v hbad
          rw [diff]
          by_cases hpv : p ∈ N v
          · rw [if_pos hpv]
            have hqv := hmin v (mem_filter.mpr ⟨mem_univ _,hpv,hbad⟩)
            have hno' : b ∉ (N v).biUnion L := by
              intro hvb
              obtain ⟨u,hu,hbu⟩ := mem_biUnion.mp hvb
              have hwu := ((card_pos.mpr ⟨b,hbu⟩).trans_le (hsize u)).trans_le (hzw u)
              have hup := hmax u (mem_filter.mpr ⟨mem_univ _,hwu⟩)
              exact hno (mem_biUnion.mpr ⟨u,move p u v q hpq hu hup hqv,hbu⟩)
            have hnew : b ∈ (N v).biUnion L' := by
              exact mem_biUnion.mpr ⟨p,hpv,by simp [L']⟩
            have hlt := card_lt_card (show (N v).biUnion L ⊂ (N v).biUnion L' from
              ⟨hsub', fun h => hno' (h hnew)⟩)
            omega
          · rw [if_neg hpv, add_zero]
            exact hold.trans (card_le_card hsub')
      · refine ⟨L,hsub,fun u => (hsize u).trans (hzw u),?_⟩
        intro v hv
        have hpv : p ∉ N v := fun h => hs ⟨v,mem_filter.mpr ⟨mem_univ _,h,hv⟩⟩
        rw [diff,if_neg hpv, add_zero]
        exact hall _ hv
    · refine ⟨fun _ => ∅,by simp,by simp,?_⟩
      intro v _
      have hw (u : Fin n) : w u = 0 := by
        apply Nat.eq_zero_of_not_pos
        exact fun h => he ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp [hw]

theorem label (key : Fin n → α) (N : Fin n → Finset (Fin n))
    (move : ∀ p u v q, p ∈ N q → u ∈ N v → key u ≤ key p → key q ≤ key v → u ∈ N q)
    (m : ℕ) (w : Fin n → ℕ) :
    ∃ L : Fin n → Finset ℕ, (∀ v, L v ⊆ range m) ∧ (∀ v, (L v).card ≤ w v) ∧
      ∀ v, m ≤ ∑ u ∈ N v, w u → range m ⊆ (N v).biUnion L := by
  obtain ⟨L,hsub,hsize,hall⟩ := labelAux key N move m w
  refine ⟨L,hsub,hsize,?_⟩
  intro v h
  by_contra hmiss
  have hsub' : (N v).biUnion L ⊆ range m := by
    intro a ha
    obtain ⟨u,_,hau⟩ := mem_biUnion.mp ha
    exact hsub u hau
  have hlt := card_lt_card (show (N v).biUnion L ⊂ range m from ⟨hsub',hmiss⟩)
  rw [card_range] at hlt
  exact hlt.not_ge (h.trans (hall v hmiss))
end RectRound.Slice
