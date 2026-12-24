module

public import RectRound.LabelBlocks

@[expose] public section

/-!
# Ordinal labels for a finite sequence of phases
An eligible vertex used by phase j has enough neighbors in all phases i ≤ j,
including its own phase. Color indices are offsets of local labels.
At an eligible vertex in the last phase, every label is witnessed.
On a horizontal slice, eligibility means meeting the chosen height.
-/
namespace RectRound.Slice
open Finset

variable {p n : ℕ} {α : Type} [LinearOrder α]

private def off (a : Fin p → ℕ) (j : Fin p) :=
  ∑ i, if i < j then a i else 0

private theorem endOff (a : Fin p → ℕ) (j : Fin p) :
    off a j + a j = ∑ i, if i ≤ j then a i else 0 := by
  unfold off
  calc
    _ = (∑ i, if i < j then a i else 0) + ∑ i, if i = j then a i else 0 := by
      rw [Fintype.sum_ite_eq']
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rcases lt_trichotomy i j with h|rfl|h
      · simp [h,h.ne,h.le]
      · simp
      · simp [h.ne',not_lt.mpr h.le,not_le.mpr h]

private theorem monotoneOff (a : Fin p → ℕ) {i j : Fin p} (h : i < j) :
    off a i + a i ≤ off a j := by
  rw [endOff]
  apply sum_le_sum
  intro q _
  split
  · next he => rw [if_pos (he.trans_lt h)]
  · exact Nat.zero_le _

private theorem findOff (a : Fin p → ℕ) (last : Fin p) (hl : ∀ i, i ≤ last)
    {k : ℕ} (hk : k < ∑ i, a i) :
    ∃ i, ∃ b < a i, off a i + b = k := by
  let s := univ.filter fun i => k < off a i + a i
  have hs : s.Nonempty := by
    refine ⟨last,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [endOff]
    simpa only [if_pos (hl _)] using hk
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image id hs
  have hki := (mem_filter.mp hi).2
  have hi' : off a i ≤ k := by
    by_cases h : i.val = 0
    · have hj (j : Fin p) : ¬j < i := by omega
      simp [off,hj]
    · let j : Fin p := ⟨i.val - 1,by omega⟩
      have hji : j < i := by show j.val < i.val; simp [j];omega
      have he : off a i = off a j + a j := by
        rw [endOff]
        apply sum_congr rfl
        intro t _
        have ht : t < i ↔ t ≤ j := by
          show t.val < i.val ↔ t.val ≤ i.val - 1
          omega
        simp [ht]
      rw [he]
      by_contra! h
      exact (not_le_of_gt hji) (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact ⟨i,k-off a i,by omega,by omega⟩

/-- The labels borne by any one vertex, ordered across phases.
The card bound is per vertex, hence valid at every point simultaneously. -/
theorem assign (key : Fin n → α) (N : Fin n → Finset (Fin n))
    (move : ∀ p u v q, p ∈ N q → u ∈ N v → key u ≤ key p → key q ≤ key v → u ∈ N q)
    (a : Fin p → ℕ) (w : Fin p → Fin n → ℕ) (M : ℕ)
    (hw : ∀ v, ∑ i, w i v ≤ M)
    (last : Fin p) (hl : ∀ i, i ≤ last) (v₀ : Fin n) (h₀ : 0 < w last v₀)
    (P : Fin n → Prop) (hv₀ : P v₀)
    (cover : ∀ i j, i ≤ j → ∀ v, 0 < w j v → P v → a i ≤ ∑ u ∈ N v, w i u) :
    ∃ L : Fin n → Finset ℕ, (∀ v, (L v).card ≤ M) ∧
      (∀ k < ∑ i, a i, ∃ u ∈ N v₀, k ∈ L u) ∧
      (∀ v, P v → ∀ k ∈ L v, ∀ t < k, ∃ u ∈ N v, t ∈ L u) := by
  classical
  choose C hs hc hall using (fun i => label key N move (a i) (w i))
  let B := fun (i : Fin p) (v : Fin n) => (C i v).image (off a i + ·)
  let L := fun v => univ.biUnion fun i => B i v
  have get (i j : Fin p) (hij : i ≤ j) (v : Fin n) (hv : 0 < w j v) (hP : P v)
      (b : ℕ) (hb : b < a i) : ∃ u ∈ N v, off a i + b ∈ L u := by
    have hi := hall i v (cover i j hij v hv hP) (mem_range.mpr hb)
    obtain ⟨u,hu,hbu⟩ := mem_biUnion.mp hi
    exact ⟨u,hu,mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨b,hbu,rfl⟩⟩⟩
  refine ⟨L,?_,?_,?_⟩
  · intro v
    exact card_biUnion_le.trans ((sum_le_sum fun i _ =>
      card_image_le.trans (hc i v)).trans (hw v))
  · intro k hk
    obtain ⟨i,b,hb,rfl⟩ := findOff a last hl hk
    exact get i last (hl i) v₀ h₀ hv₀ b hb
  · intro v hP k hk t ht
    obtain ⟨j,_,hjk⟩ := mem_biUnion.mp hk
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hjk
    have hcj : c < a j := mem_range.mp (hs j v hc')
    have hv := (card_pos.mpr ⟨c,hc'⟩).trans_le (hc j v)
    have hsum : off a j + a j ≤ ∑ i, a i := by
      rw [endOff]
      exact sum_le_sum fun i _ => by split <;> simp
    obtain ⟨i,b,hb,rfl⟩ := findOff a last hl (show t < ∑ i, a i by omega)
    have hij : i ≤ j := by
      by_contra! h
      have := monotoneOff a h
      omega
    exact get i j hij v hv hP b hb

end RectRound.Slice
