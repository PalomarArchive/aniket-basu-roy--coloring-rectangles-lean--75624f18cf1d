module

public import ColoringRectangles.Main
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Point cliques and completion of a residual family

The point table is fixed before any deletions. Each entry pairs the left
coordinate of one input rectangle with the bottom coordinate of another.
All rectangles are closed. Even for equal endpoints or repeated rectangles,
distinct input indices remain distinct vertices.
-/

namespace RectRound

open ColoringRectangles Compression Finset

variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)

local instance pointDecidable (A : Compression.Rect α) (x y : α) :
    Decidable (A.atPoint x y) := by
  unfold Rect.atPoint
  infer_instance

/-- Membership in the point clique indexed by a pair of original vertices. -/
def points (j : Fin n × Fin n) : Finset (Fin n) :=
  univ.filter fun v => (R v).atPoint (R j.1).left (R j.2).bottom

theorem mem_points {v : Fin n} {j : Fin n × Fin n} :
    v ∈ points R j ↔ (R v).atPoint (R j.1).left (R j.2).bottom := by
  simp only [points, mem_filter, mem_univ, true_and]

theorem points_span : ∀ v : Fin n, ∃ j, v ∈ points R j := by
  intro v
  exact ⟨(v, v), (mem_points R).2 ⟨⟨le_rfl, (R v).widthOK⟩, le_rfl, (R v).heightOK⟩⟩

/-- A pairwise intersecting, nonempty family is contained in one entry of
the fixed table. The maximizing indices for the two axes can be different. -/
theorem clique_point {I : Type} [Fintype I] [Nonempty I] (f : I → Fin n)
    (pair : ∀ a b, a ≠ b → (R (f a)).meets (R (f b))) :
    ∃ j, ∀ a, f a ∈ points R j := by
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (fun i => (R (f i)).left) univ_nonempty
  obtain ⟨q, _, hq⟩ := univ.exists_max_image (fun i => (R (f i)).bottom) univ_nonempty
  refine ⟨(f p, f q), fun i => (mem_points R).2
    ⟨⟨hp i (mem_univ i), ?_⟩, hq i (mem_univ i), ?_⟩⟩
  · by_cases h : p = i
    · subst p
      exact (R (f i)).widthOK
    obtain ⟨_, _, ha, hb⟩ := pair p i h
    exact ha.1.1.trans hb.1.2
  · by_cases h : q = i
    · subst q
      exact (R (f i)).heightOK
    obtain ⟨_, _, ha, hb⟩ := pair q i h
    exact ha.2.1.trans hb.2.2

theorem points_meet (v u : Fin n) :
    (R v).meets (R u) ↔ ∃ j, v ∈ points R j ∧ u ∈ points R j := by
  constructor
  · rintro ⟨x, y, hv, hu⟩
    let f : Bool → Fin n := fun b => if b then u else v
    have hp : ∀ b, (R (f b)).atPoint x y := by
      intro b
      cases b
      · exact hv
      · exact hu
    obtain ⟨j, hj⟩ := clique_point R f (fun a b _ => ⟨x, y, hp a, hp b⟩)
    exact ⟨j, hj false, hj true⟩
  · rintro ⟨j, hv, hu⟩
    exact ⟨_, _, (mem_points R).1 hv, (mem_points R).1 hu⟩

/-- Restrict to U by reindexing. A forbidden clique would inject into a
residual point clique of size at most w. -/
theorem residual_clique (U : Finset (Fin n)) (w : ℕ)
    (hw : ∀ j, (U ∩ points R j).card ≤ w) {m : ℕ} (e : Fin m ≃ U) :
    Compression.CliqueAtMost (fun i => R (e i).val) w := by
  rintro ⟨f, inj, pair⟩
  let g : Fin (w+1) → Fin n := fun a => (e (f a)).val
  have hg : Function.Injective g := by
    intro a b heq
    exact inj a b (e.injective (Subtype.ext heq))
  obtain ⟨j, hj⟩ := clique_point R g pair
  have sub : univ.image g ⊆ U ∩ points R j := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨(e (f a)).property, hj a⟩
  have bad := (card_le_card sub).trans (hw j)
  rw [card_image_of_injective _ hg, Finset.card_fin] at bad
  exact Nat.not_succ_le_self w bad

/-- Theorem 2 supplies a completion for any residual family, including
the empty family at w = 0. Values outside U are immaterial. -/
theorem complete (U : Finset (Fin n)) (w : ℕ)
    (hw : ∀ j, (U ∩ points R j).card ≤ w) :
    ∃ c : Fin n → ℕ, (∀ v ∈ U, c v < 9973*w) ∧
      ∀ j, ∀ v ∈ U ∩ points R j, ∀ u ∈ U ∩ points R j, c v = c u → v = u := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨c, hc⟩ := ordinaryColoring (fun _ _ _ => le_trans) le_total
    (fun i => R (e i).val) (residual_clique R U w hw e)
  refine ⟨fun v => if hv : v ∈ U then (c (e.symm ⟨v, hv⟩)).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    have lt := (c (e.symm ⟨v, hv⟩)).isLt
    omega
  · intro j v hv u hu heq
    obtain ⟨hvU, hvp⟩ := mem_inter.mp hv
    obtain ⟨huU, hup⟩ := mem_inter.mp hu
    simp only [dif_pos hvU, dif_pos huU] at heq
    have eq := hc (e.symm ⟨v, hvU⟩) (e.symm ⟨u, huU⟩) (R j.1).left (R j.2).bottom
      (by simpa only [Equiv.apply_symm_apply] using (mem_points R).1 hvp)
      (by simpa only [Equiv.apply_symm_apply] using (mem_points R).1 hup)
      (Fin.ext heq)
    exact congrArg Subtype.val (e.symm.injective eq)

end RectRound
