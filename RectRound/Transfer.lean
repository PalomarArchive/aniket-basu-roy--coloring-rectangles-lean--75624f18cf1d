module

public import RectRound.Results

@[expose] public section

/-!
# Residual covers from the numerical part of Theorem 1

Each nonempty residual family is reindexed on a consecutive set of
vertices. Its new point table can omit some points of the original table.
The surviving entries suffice for the upper bound on depth. The strict
gap between the two coefficients in Theorem 1 avoids any assumption
that the infimum is attained. This transfer is existential.
-/

namespace RectRound
open Finset ColoringRectangles Compression

variable {α : Type} [LinearOrder α] {n m : ℕ}
  (R : Fin n → Compression.Rect α) (U : Vertices n)

/-- Every point in the reindexed table occurs among the original points. -/
theorem reindex_depth (g : Fin m → Fin n) (inj : Function.Injective g)
    (sub : ∀ i, g i ∈ U) :
    depth (points (R ∘ g)) univ ≤ depth (points R) U := by
  refine Finset.sup_le ?_
  intro j _
  have inc : (univ ∩ points (R ∘ g) j).image g ⊆ U ∩ points R (g j.1, g j.2) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨sub a, (mem_points R).mpr
      ((mem_points (R ∘ g)).mp (mem_inter.mp ha).2)⟩
  apply le_trans _ (size_le (points R) U (g j.1, g j.2))
  rw [size, ← card_image_of_injective _ inj]
  exact card_le_card inc

/-- Lift every class back to the old labels. Both its coefficient and
the coverage at each corresponding vertex are preserved. -/
theorem reindex_cover (g : Fin m → Fin n) (inj : Function.Injective g)
    (sub : ∀ i, g i ∈ U) (onto : ∀ v ∈ U, ∃ i, g i = v)
    (c : Cover (points (R ∘ g)) univ) :
    ∃ d : Cover (points R) U, d.cost = c.cost := by
  refine ⟨⟨c.d, fun i => (c.set i).image g, c.wt, ?_, ?_, c.nn, ?_⟩, rfl⟩
  · intro i v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact sub a
  · intro i
    apply (indep_iff R _).mpr
    intro u hu v hv ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact (indep_iff (R ∘ g) _).mp (c.ind i) a ha b hb (fun h => ne (congrArg g h))
  · intro v hv
    obtain ⟨a, rfl⟩ := onto v hv
    have eq (i) : g a ∈ (c.set i).image g ↔ a ∈ c.set i := by
      refine ⟨?_, mem_image_of_mem g⟩
      intro h
      obtain ⟨b, hb, he⟩ := mem_image.mp h
      exact inj he ▸ hb
    simpa only [eq] using c.covers a (mem_univ a)

/-- Only the 6γ bound on the value of the fractional LP is used.
In particular no polynomial bound on the supports is concluded here. -/
theorem residual_of_fractional {α : Type} [LinearOrder α]
    (F : ∀ {m : ℕ} [NeZero m] (S : Fin m → Compression.Rect α),
      chiF S ≤ 6 * gamma * (depth (points S) univ : ℝ))
    {n : ℕ} (R : Fin n → Compression.Rect α) :
    Nonempty (Residual (points R) K) := by
  have cheap (U : Vertices n) : ∃ c : Cover (points R) U,
      c.cost ≤ K * depth (points R) U := by
    by_cases hu : U.Nonempty
    · letI : NeZero U.card := ⟨(card_pos.mpr hu).ne'⟩
      let e := U.equivFin.symm
      let g : Fin U.card → Fin n := fun i => (e i).val
      have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
      have sub : ∀ i, g i ∈ U := fun i => (e i).property
      have onto : ∀ v ∈ U, ∃ i, g i = v := by
        intro v hv
        exact ⟨e.symm ⟨v,hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
      have hγ : 0 < gamma := by unfold gamma; positivity
      have hp : (0 : ℝ) < depth (points R) U :=
        Nat.cast_pos.mpr (depth_pos (points R) (points_span R) hu)
      have gap : chiF (R ∘ g) < K * depth (points R) U := by
        calc
          _ ≤ 6 * gamma * (depth (points (R ∘ g)) univ : ℝ) := F _
          _ ≤ 6 * gamma * (depth (points R) U : ℝ) := mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (reindex_depth R U g inj sub)) (by positivity)
          _ < _ := mul_lt_mul_of_pos_right (by unfold K; linarith only [hγ]) hp
      unfold chiF chi at gap
      obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
        ⟨_, Set.mem_range_self (singletons (points (R ∘ g)))⟩ gap
      obtain ⟨d, hd⟩ := reindex_cover R U g inj sub onto c
      exact ⟨d, hd.trans_le hc.le⟩
    · rw [not_nonempty_iff_eq_empty.mp hu]
      let c : Cover (points R) ∅ :=
        ⟨0, fun _ => ∅, fun _ => 0, fun _ => empty_subset _,
          fun _ _ => by simp [size], fun _ => le_rfl, by simp⟩
      refine ⟨c, ?_⟩
      simp only [c, Cover.cost, sum_const_zero]
      exact mul_nonneg (by linarith only [two_lt_K]) (Nat.cast_nonneg _)
  choose give bound using cheap
  exact ⟨⟨give, bound⟩⟩

end RectRound
