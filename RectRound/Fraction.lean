module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Point-clique incidence, fractional coloring and averaging on a residual set.
The infimum formulation avoids assuming attainment of the fractional optimum. -/
open Finset
noncomputable section
namespace RectRound
variable {n : ℕ} {J : Type} [Fintype J] (C : J → Finset (Fin n))
abbrev Vertices (n : ℕ) := Finset (Fin n)
def size (U : Vertices n) (j : J) := (U ∩ C j).card
def depth (U : Vertices n) := Finset.univ.sup (size C U)
def Indep (U : Vertices n) := ∀ j, size C U j ≤ 1
def Spans := ∀ v : Fin n, ∃ j, v ∈ C j

theorem size_le (U : Vertices n) (j : J) : size C U j ≤ depth C U :=
  le_sup (f := size C U) (mem_univ j)

theorem depth_eq [Nonempty J] (U : Vertices n) : ∃ j, depth C U = size C U j := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (size C U)
  exact ⟨j,e⟩

theorem depth_pos (cov : Spans C) {U : Vertices n} (hu : U.Nonempty) :
    1 ≤ depth C U := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨j,h⟩ := cov v
  exact le_trans (card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,h⟩⟩) (size_le C U j)

omit [Fintype J] in
theorem indep_mono {A B : Vertices n} (h : Indep C B) (sub : A ⊆ B) : Indep C A :=
  fun j => le_trans (card_le_card (inter_subset_inter_right sub)) (h j)

structure Cover (U : Vertices n) where
  d : ℕ
  set : Fin d → Vertices n
  wt : Fin d → ℝ
  sub : ∀ i, set i ⊆ U
  ind : ∀ i, Indep C (set i)
  nn : ∀ i, 0 ≤ wt i
  covers : ∀ v ∈ U, 1 ≤ ∑ i, if v ∈ set i then wt i else 0

variable {C}
def Cover.cost {U : Vertices n} (c : Cover C U) := ∑ i, c.wt i
def mass (u : Fin n → ℝ) (A : Vertices n) := ∑ v ∈ A, u v
variable (C)
def singletons : Cover C univ where
  d := n
  set i := {i}
  wt _ := 1
  sub _ := subset_univ _
  ind i j := (card_le_card inter_subset_left).trans (card_singleton i).le
  nn _ := zero_le_one
  covers v _ := by simp

def chi := sInf (Set.range fun c : Cover C univ => c.cost)

omit [Fintype J] in
theorem chi_le : chi C ≤ (n : ℝ) := by
  have b : BddBelow (Set.range fun c : Cover C univ => c.cost) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c,rfl⟩
    exact sum_nonneg fun i _ => c.nn i
  have h := csInf_le b (Set.mem_range_self (f := fun c : Cover C univ => c.cost) (singletons C))
  change chi C ≤ ∑ _i : Fin n, (1 : ℝ) at h
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h

variable {C}
omit [Fintype J] in
theorem average {B U : Vertices n} (c : Cover C B) (sub : U ⊆ B)
    (u : Fin n → ℝ) (hu : ∀ v, 0 ≤ u v) {M : ℝ}
    (h : ∀ i, mass u (U ∩ c.set i) ≤ M) : mass u U ≤ c.cost * M := by
  calc
    mass u U ≤ ∑ v ∈ U, (∑ i, if v ∈ c.set i then c.wt i else 0) * u v :=
      sum_le_sum fun v hv => le_mul_of_one_le_left (hu v) (c.covers v (sub hv))
    _ = ∑ i, c.wt i * mass u (U ∩ c.set i) := by
      simp only [sum_mul, mass, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [ite_mul, zero_mul, sum_ite_mem]
    _ ≤ ∑ i, c.wt i * M := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (c.nn i)
    _ = c.cost * M := (sum_mul ..).symm

omit [Fintype J] in
theorem frac_average (C : J → Vertices n) (U : Vertices n)
    (u : Fin n → ℝ) (hu : ∀ v, 0 ≤ u v) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ A ⊆ U, Indep C A → mass u A ≤ M) : mass u U ≤ chi C * M := by
  have all : ∀ c : Cover C univ, mass u U ≤ c.cost * M := fun c =>
    average c (subset_univ U) u hu fun i =>
      h _ inter_subset_left (indep_mono C (c.ind i) inter_subset_right)
  rcases hm.eq_or_lt with e|p
  · rw [← e, mul_zero]
    simpa [← e] using all (singletons C)
  apply (div_le_iff₀ p).mp
  apply le_csInf ⟨_, Set.mem_range_self (singletons C)⟩
  rintro _ ⟨c,rfl⟩
  exact (div_le_iff₀ p).mpr (all c)

theorem depth_le_chi (C : J → Vertices n) [Nonempty J] :
    (depth C univ : ℝ) ≤ chi C := by
  obtain ⟨j,e⟩ := depth_eq C univ
  let u := fun v => if v ∈ C j then (1:ℝ) else 0
  have eq (A : Vertices n) : mass u A = (size C A j : ℝ) := by
    simp only [mass, u, sum_boole, filter_mem_eq_inter, size]
  have b := frac_average C univ u (fun v => by unfold u; split <;> norm_num)
    zero_le_one (fun A _ ha => by rw [eq]; exact_mod_cast ha j)
  rw [e, ← eq]
  simpa using b

theorem chi_pos (C : J → Vertices n) [Nonempty J] [NeZero n] (cov : Spans C) :
    1 ≤ chi C := by
  apply le_trans _ (depth_le_chi C)
  exact_mod_cast depth_pos C cov univ_nonempty

end RectRound
