module

public import RectRound.TheoremOne

@[expose] public section

/-!
# Clique number, finite LP size and residual fractional covers

These corollaries connect the geometric depth table with the graph
parameters, including the empty table. Counting actual LP rows includes
zero-rate constraints. The residual contract is realized using the same
small, rational LP palettes throughout the Section 6 iteration.
-/
namespace RectRound
open Classical Finset ColoringRectangles.Compression
noncomputable section
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

def cliqueNumber : ℕ :=
  (univ.filter fun A : Vertices n =>
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (R i).meets (R j)).sup Finset.card

theorem clique_eq_depth : cliqueNumber R = depth (points R) univ := by
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro A ha
    by_cases ne : A.Nonempty
    · haveI : Nonempty A := ⟨⟨ne.choose,ne.choose_spec⟩⟩
      have pair := (mem_filter.mp ha).2
      obtain ⟨p,hp⟩ := clique_point R (fun i : A => i.val)
        (fun i j ne => pair i.val i.property j.val j.property (fun eq => ne (Subtype.ext eq)))
      apply le_trans _ (size_le (points R) univ p)
      exact card_le_card fun i hi => mem_inter.mpr ⟨mem_univ _,hp ⟨i,hi⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  · refine Finset.sup_le ?_
    intro p _
    apply Finset.le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_univ _,fun i hi j hj _ =>
      (points_meet R i j).mpr ⟨p,(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩⟩

theorem theorem1_graph : chiF R ≤ 6 * gamma * (cliqueNumber R : ℝ) := by
  rw [clique_eq_depth]
  exact theorem1 R

theorem LP.matrix_size (U : Vertices n) :
    (LP.Vertex.rows R U).card ≤ 2*n*n + 4*n := by
  have h (A : Vertices n) : A.card ≤ n := by simpa using A.card_le_univ
  unfold LP.Vertex.rows
  refine (card_union_le _ _).trans ?_
  refine le_trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le)
    (Nat.add_le_add (card_union_le _ _) card_image_le)) ?_
  refine le_trans (Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.add_le_add (card_image_le.trans (h _)) card_image_le) le_rfl)) ?_
  simp only [card_univ,Fintype.card_fin]
  have := LP.row_bound R U
  omega

variable [DenselyOrdered α]

/-- Lift an LP solution on the reindexed residual, preserving the support
and a common denominator certificate. This includes U = ∅. -/
theorem small_residual_cover (U : Vertices n) :
    ∃ d : Cover (points R) U, d.cost ≤ K * depth (points R) U ∧
      d.d ≤ U.card * (U.card+1) ∧
      ∃ Q : ℕ, 0 < Q ∧ Q < 2^(U.card*(U.card*U.card)+1) ∧
        ∀ j, ∃ a : ℕ, a < 2^((U.card+1)*(U.card*U.card)+4) ∧ (a : ℝ) = Q * d.wt j := by
  let e := U.equivFin.symm
  let g : Fin U.card → Fin n := fun i => (e i).val
  have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  have sub : ∀ i, g i ∈ U := fun i => (e i).property
  have onto : ∀ v ∈ U, ∃ i, g i = v := by
    intro v hv
    exact ⟨e.symm ⟨v,hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
  obtain ⟨C,small,cost,Q,hq,sq,grid⟩ := theorem1_lp (R ∘ g)
  let c := C.realCover
  have bound : c.cost ≤ K * depth (points R) U := by
    have eCost : c.cost = (C.cost : ℝ) := by
      unfold RationalColoring.cost
      rw [Rat.cast_sum]
      rfl
    rw [eCost]
    exact cost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reindex_depth R U g inj sub))
      (by linarith [two_lt_K]))
  refine ⟨⟨c.d, fun i => (c.set i).image g, c.wt, ?_, ?_, c.nn, ?_⟩, bound, small, Q, hq, sq, ?_⟩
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

  · intro j
    obtain ⟨a,ha,eq⟩ := grid j
    refine ⟨a,ha,?_⟩
    change (a : ℝ) = Q * (C.wt j : ℝ)
    exact_mod_cast eq

def lpResidual : Residual (points R) K where
  give U := (small_residual_cover R U).choose
  cheap U := (small_residual_cover R U).choose_spec.1

theorem lpResidual_size (U : Vertices n) :
    ((lpResidual R).give U).d ≤ U.card * (U.card+1) :=
  (small_residual_cover R U).choose_spec.2.1

theorem theorem3_packing (α : Type) [LinearOrder α] [DenselyOrdered α]
    {ρ ε : ℝ} (hρ : 2 < ρ) (hK : ρ < K) (hε : 0 < ε) :
    ∃ (r : ℚ) (hr : 1 < (r:ℝ)) (B : ℝ), 0 < B ∧
    ∀ {n : ℕ} [NeZero n] (R : Fin n → Rect α)
      (P : FullNatPacking (points R) ρ),
      let k := (rounding (points_span R) P.restrict.toPacking (lpResidual R) hρ r hr).best
      Proper R k ∧ (k:ℝ) ≤ (ρ * (1 + Real.log (K/ρ)) + ε) * chiF R
        + B * Real.log (2*n) := by
  obtain ⟨r,hr,B,hB,h⟩ := theorem3 hρ hK hε
  exact ⟨r,hr,B,hB,fun S P => h S P.restrict.toPacking (lpResidual S)⟩

theorem corollary4_packing (α : Type) [LinearOrder α] [DenselyOrdered α]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ r : ℚ) (hρ : 2 < (ρ:ℝ)) (hr : 1 < (r:ℝ)) (B : ℝ),
    (ρ:ℝ) < K ∧ 0 < B ∧ ∀ {m : ℕ} [NeZero m] (S : Fin m → Rect α)
      (P : FullNatPacking (points S) ρ),
      let k := (rounding (points_span S) P.restrict.toPacking (lpResidual S) hρ r hr).best
      Proper S k ∧ (k:ℝ) ≤ (2 + 2 * Real.log (4*gamma) + ε) * chiF S
        + B * Real.log (2*m) := by
  obtain ⟨ρ,r,hρ,hr,B,hK,hB,h⟩ := corollary4 hε
  exact ⟨ρ,r,hρ,hr,B,hK,hB,fun S P => h S P.restrict.toPacking (lpResidual S)⟩

end
end RectRound
