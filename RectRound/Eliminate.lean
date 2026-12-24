module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing arbitrarily small rational slack

A finite family of weak linear inequalities has right-hand sides b + d δ.
If the system has rational solutions for arbitrarily small positive rational
δ, it also has a rational solution at δ = 0.

We eliminate one coordinate at a time by Fourier–Motzkin elimination,
keeping the affine dependence on δ. Only the system with no coordinates
left needs a limiting argument, which uses a single rational test value.
-/

namespace RectRound.LP
open Finset

structure Row (ι : Type) where
  c : ι → ℚ
  b : ℚ
  d : ℚ

def Often (P : ℚ → Prop) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ ≤ ε ∧ P δ

variable {ι : Type}

private def lhs (s : Finset ι) (x : ι → ℚ) (r : Row ι) : ℚ :=
  ∑ j ∈ s, r.c j * x j

/-- Combine a lower bound l with an upper bound u on coordinate i. -/
private def combine (i : ι) (l u : Row ι) : Row ι :=
  ⟨fun j => u.c i * l.c j - l.c i * u.c j,
    u.c i * l.b - l.c i * u.b, u.c i * l.d - l.c i * u.d⟩

private theorem lhs_combine (s : Finset ι) (x : ι → ℚ) (i : ι) (l u : Row ι) :
    lhs s x (combine i l u) = u.c i * lhs s x l - l.c i * lhs s x u := by
  simp only [lhs,combine,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

private def lower (i : ι) (R : Finset (Row ι)) := R.filter fun r => r.c i < 0
private def upper (i : ι) (R : Finset (Row ι)) := R.filter fun r => 0 < r.c i

private noncomputable def project (i : ι) (R : Finset (Row ι)) : Finset (Row ι) := by
  classical
  exact (R.filter fun r => r.c i = 0) ∪
    ((lower i R).product (upper i R)).image (fun p => combine i p.1 p.2)

/-- Any compatible finite lists of rational bounds can be separated by a
rational, including when one or both lists are empty. -/
private theorem separate (A B : Finset ℚ) (h : ∀ l ∈ A, ∀ u ∈ B, l ≤ u) :
    ∃ t : ℚ, (∀ l ∈ A, l ≤ t) ∧ (∀ u ∈ B, t ≤ u) := by
  by_cases ha : A.Nonempty
  · exact ⟨A.max' ha,fun l hl => A.le_max' l hl,h _ (A.max'_mem ha)⟩
  · by_cases hb : B.Nonempty
    · exact ⟨B.min' hb,fun l hl => (ha ⟨l,hl⟩).elim,fun u hu => B.min'_le u hu⟩
    · exact ⟨0,fun l hl => (ha ⟨l,hl⟩).elim,fun u hu => (hb ⟨u,hu⟩).elim⟩

private theorem constant_case (b d : ℚ) (h : Often fun δ => 0 ≤ b + d * δ) :
    0 ≤ b := by
  by_contra! hb
  have hp : 0 < |d| + 1 := by linarith [abs_nonneg d]
  obtain ⟨δ,hδ,hε,hbd⟩ := h (-b / (|d|+1)) (div_pos (neg_pos.mpr hb) hp)
  have hsmall := (le_div_iff₀ hp).mp hε
  have hmul := mul_le_mul_of_nonneg_right (le_abs_self d) hδ.le
  linarith

variable [DecidableEq ι] {s : Finset ι} {i : ι} {R : Finset (Row ι)} {x : ι → ℚ}

private theorem lhs_insert (hi : i ∉ s) (x : ι → ℚ) (r : Row ι) :
    lhs (insert i s) x r = r.c i * x i + lhs s x r := sum_insert hi

/-- Projection preserves feasibility pointwise in δ. -/
private theorem restrict (hi : i ∉ s) {δ : ℚ}
    (h : ∀ r ∈ R, lhs (insert i s) x r ≤ r.b + r.d * δ) :
    ∀ r ∈ project i R, lhs s x r ≤ r.b + r.d * δ := by
  classical
  intro r hr
  rcases mem_union.mp hr with hz|hp
  · obtain ⟨hr',hz'⟩ := mem_filter.mp hz
    simpa [lhs_insert hi,hz'] using h r hr'
  · obtain ⟨⟨l,u⟩,hlu,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hu⟩ := mem_product.mp hlu
    obtain ⟨hlr,hln⟩ := mem_filter.mp hl
    obtain ⟨hur,hup⟩ := mem_filter.mp hu
    have hl' := h l hlr
    have hu' := h u hur
    rw [lhs_insert hi] at hl' hu'
    have h₁ := mul_le_mul_of_nonneg_left hl' hup.le
    have h₂ := mul_le_mul_of_nonpos_left hu' hln.le
    rw [lhs_combine]
    simp only [combine]
    linarith

/-- Lift a solution of the projected system at zero by choosing a value
between the largest lower bound and the smallest upper bound. -/
private theorem extend (hi : i ∉ s) (h : ∀ r ∈ project i R, lhs s x r ≤ r.b) :
    ∃ y : ι → ℚ, ∀ r ∈ R, lhs (insert i s) y r ≤ r.b := by
  classical
  let edge := fun r : Row ι => (r.b - lhs s x r) / r.c i
  have sep : ∀ l ∈ (lower i R).image edge, ∀ u ∈ (upper i R).image edge, l ≤ u := by
    intro a ha b hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hln : l.c i < 0 := (mem_filter.mp hl).2
    have hup : 0 < u.c i := (mem_filter.mp hu).2
    have hc := h (combine i l u) (mem_union.mpr (Or.inr
      (mem_image.mpr ⟨(l,u),mem_product.mpr ⟨hl,hu⟩,rfl⟩)))
    rw [lhs_combine] at hc
    simp only [combine] at hc
    unfold edge
    rw [le_div_iff₀ hup, div_mul_eq_mul_div, div_le_iff_of_neg hln]
    linarith
  obtain ⟨t,htl,htu⟩ := separate _ _ sep
  refine ⟨Function.update x i t,?_⟩
  intro r hr
  have fixed : lhs s (Function.update x i t) r = lhs s x r := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  rw [lhs_insert hi,fixed,Function.update_self]
  rcases lt_trichotomy (r.c i) 0 with hn|hz|hp
  · have ht := htl _ (mem_image_of_mem edge (show r ∈ lower i R from mem_filter.mpr ⟨hr,hn⟩))
    have := (div_le_iff_of_neg hn).mp ht
    linarith
  · rw [hz,zero_mul,zero_add]
    exact h r (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr,hz⟩)))
  · have ht := htu _ (mem_image_of_mem edge (show r ∈ upper i R from mem_filter.mpr ⟨hr,hp⟩))
    have := (le_div_iff₀ hp).mp ht
    linarith

private theorem exact_on (s : Finset ι) (rows : Finset (Row ι))
    (h : Often fun δ => ∃ x : ι → ℚ, ∀ r ∈ rows, lhs s x r ≤ r.b + r.d * δ) :
    ∃ x : ι → ℚ, ∀ r ∈ rows, lhs s x r ≤ r.b := by
  induction s using Finset.induction_on generalizing rows with
  | empty =>
    refine ⟨fun _ => 0,?_⟩
    intro r hr
    simp only [lhs,sum_empty]
    apply constant_case r.b r.d
    intro ε hε
    obtain ⟨δ,hδ,hδε,x,hx⟩ := h ε hε
    exact ⟨δ,hδ,hδε,by simpa [lhs] using hx r hr⟩
  | @insert i s hi ih =>
    have hp : Often fun δ => ∃ x : ι → ℚ, ∀ r ∈ project i rows, lhs s x r ≤ r.b + r.d * δ := by
      intro ε hε
      obtain ⟨δ,hδ,hδε,x,hx⟩ := h ε hε
      exact ⟨δ,hδ,hδε,x,restrict hi hx⟩
    obtain ⟨x,hx⟩ := ih (project i rows) hp
    exact extend hi hx

theorem exact_rows {ι : Type} [Fintype ι] [DecidableEq ι] (rows : Finset (Row ι))
    (h : Often fun δ => ∃ x : ι → ℚ, ∀ r ∈ rows, (∑ j, r.c j * x j) ≤ r.b + r.d * δ) :
    ∃ x : ι → ℚ, ∀ r ∈ rows, (∑ j, r.c j * x j) ≤ r.b :=
  exact_on univ rows h

end RectRound.LP
