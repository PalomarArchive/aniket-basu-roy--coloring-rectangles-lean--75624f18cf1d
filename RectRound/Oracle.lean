module

public import RectRound.Fraction

@[expose] public section

/-! Oracle contracts and the two competing classes. No guarantee is required
of the packing routine on irrational objective vectors. -/
open Finset
noncomputable section
namespace RectRound
variable {n : ℕ} {J : Type} {C : J → Vertices n} {ρ K : ℝ}

def Admissible (u : Fin n → ℝ) := ∀ v, 0 ≤ u v ∧ ∃ q : ℚ, (q:ℝ) = u v
def Valid (C : J → Vertices n) (U A : Vertices n) :=
  A ⊆ U ∧ Indep C A ∧ (U.Nonempty → A.Nonempty)

/-- Polynomial time is a separate obligation. The ratio contract only compares
the selected weight with the weight of each feasible competitor. -/
structure Packing (C : J → Vertices n) (ρ : ℝ) where
  pick : Vertices n → (Fin n → ℝ) → Vertices n
  spec : ∀ U u, Admissible u →
    pick U u ⊆ U ∧ Indep C (pick U u) ∧
    ∀ I ⊆ U, Indep C I → mass u I ≤ ρ * mass u (pick U u)

/-- A finite search witnesses consistency of the contract. -/
theorem packing_exists (C : J → Vertices n) (hρ : 1 ≤ ρ) : Nonempty (Packing C ρ) := by
  classical
  let F := fun U : Vertices n => U.powerset.filter (Indep C)
  have h (U : Vertices n) (u : Fin n → ℝ) :
      ∃ A ∈ F U, ∀ I ∈ F U, mass u I ≤ mass u A := by
    apply exists_max_image
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun j => by simp [size]⟩⟩
  choose pick hp hb using h
  refine ⟨⟨pick,fun U u hu => ?_⟩⟩
  obtain ⟨s,i⟩ := mem_filter.mp (hp U u)
  refine ⟨mem_powerset.mp s,i,fun I sub ind => ?_⟩
  exact (hb U u I (mem_filter.mpr ⟨mem_powerset.mpr sub,ind⟩)).trans
    (le_mul_of_one_le_left (sum_nonneg (fun v _ => (hu v).1)) hρ)

theorem mass_nn {u : Fin n → ℝ} (h : Admissible u) (I : Vertices n) : 0 ≤ mass u I :=
  sum_nonneg fun v _ => (h v).1

theorem valid_of_ratio {U A : Vertices n} {u : Fin n → ℝ}
    (pos : ∀ v, 0 < u v) (sub : A ⊆ U) (ind : Indep C A)
    (ratio : ∀ I ⊆ U, Indep C I → mass u I ≤ ρ * mass u A) : Valid C U A := by
  refine ⟨sub,ind,?_⟩
  rintro ⟨v,hv⟩
  have b := ratio {v} (singleton_subset_iff.mpr hv) (fun j =>
    (card_le_card inter_subset_left).trans (card_singleton v).le)
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at b
  exact not_le.mpr (pos v) (by simpa [mass] using b)

def weight [Fintype J] (C : J → Vertices n) (p : J → ℝ) (v : Fin n) :=
  ∑ j, if v ∈ C j then p j else 0

variable [Fintype J]

theorem weight_spec (cov : Spans C) {p : J → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, ∃ q : ℚ, (q:ℝ) = p j) :
    Admissible (weight C p) ∧ ∀ v, 0 < weight C p v := by
  have pos (v : Fin n) : 0 < weight C p v := by
    obtain ⟨j,h⟩ := cov v
    exact sum_pos' (fun i _ => by split; exact (hp i).le; exact le_rfl)
      ⟨j,mem_univ j, by simpa [h] using hp j⟩
  choose q eq using hq
  refine ⟨fun v => ⟨(pos v).le, ∑ j, if v ∈ C j then q j else 0, ?_⟩,pos⟩
  change Rat.castHom ℝ _ = _
  rw [map_sum]
  simp [weight, apply_ite, eq]

theorem total_weight (C : J → Vertices n) (p : J → ℝ) (A : Vertices n) :
    mass (weight C p) A = ∑ j, (size C A j : ℝ) * p j := by
  unfold mass weight
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_mem A (C j) (fun _ => p j), sum_const, nsmul_eq_mul]
  rfl

omit [Fintype J] in
theorem ratio_gain (hρ : 0 ≤ ρ) (U : Vertices n) {u : Fin n → ℝ} (hu : Admissible u)
    {A : Vertices n} (ratio : ∀ I ⊆ U, Indep C I → mass u I ≤ ρ * mass u A) :
    mass u U ≤ (ρ * chi C) * mass u A := by
  have b := frac_average C U u (fun v => (hu v).1)
    (mul_nonneg hρ (mass_nn hu A)) ratio
  rwa [mul_comm ρ, mul_assoc]

/-- Residual version of the constructive fractional bound in Theorem 1. -/
structure Residual (C : J → Vertices n) [Fintype J] (K : ℝ) where
  give : ∀ U, Cover C U
  cheap : ∀ U, (give U).cost ≤ K * depth C U

/-- Compare a packing class with every class of a computed cover. The
packing class itself is a candidate even for the empty residual set. -/
def candidates {U : Vertices n} (c : Cover C U) (A : Vertices n) :=
  insert A (univ.image c.set)

omit [Fintype J] in
theorem max_class {U : Vertices n} (c : Cover C U) (A : Vertices n) (u : Fin n → ℝ) :
    ∃ I ∈ candidates c A, ∀ B ∈ candidates c A, mass u B ≤ mass u I :=
  exists_max_image _ _ ⟨A, mem_insert_self ..⟩

def both (O : Packing C ρ) (F : Residual C K) (U : Vertices n) (u : Fin n → ℝ) :=
  (max_class (F.give U) (O.pick U u) u).choose

theorem both_spec (O : Packing C ρ) (F : Residual C K) (hρ : 0 ≤ ρ)
    (U : Vertices n) {u : Fin n → ℝ} (hu : Admissible u) (pos : ∀ v, 0 < u v) :
    Valid C U (both O F U u) ∧
    mass u U ≤ min (ρ * chi C) (K * depth C U) * mass u (both O F U u) := by
  let A := both O F U u
  let c := F.give U
  obtain ⟨ha,hb⟩ : A ∈ candidates c (O.pick U u) ∧
      ∀ B ∈ candidates c (O.pick U u), mass u B ≤ mass u A :=
    (max_class _ _ _).choose_spec
  obtain ⟨so,io,ro⟩ := O.spec U u hu
  have subind : A ⊆ U ∧ Indep C A := by
    rcases mem_insert.mp ha with e|e
    · exact e.symm ▸ And.intro so io
    obtain ⟨i,_,hi⟩ := mem_image.mp e
    rw [← hi]
    exact ⟨c.sub i,c.ind i⟩
  have ra : ∀ I ⊆ U, Indep C I → mass u I ≤ ρ * mass u A := fun I sub ind =>
    (ro I sub ind).trans (mul_le_mul_of_nonneg_left (hb _ (mem_insert_self ..)) hρ)
  refine ⟨valid_of_ratio pos subind.1 subind.2 ra,?_⟩
  have r1 := ratio_gain hρ U hu ra
  have r2 : mass u U ≤ (K * depth C U) * mass u A := by
    refine le_trans (average c (Subset.refl U) u (fun v => (hu v).1) ?_)
      (mul_le_mul_of_nonneg_right (F.cheap U) (mass_nn hu A))
    intro i
    rw [inter_eq_right.mpr (c.sub i)]
    exact hb _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  rcases min_choice (ρ * chi C) (K * depth C U) with e|e
  · rw [e]; exact r1
  · rw [e]; exact r2

end RectRound
