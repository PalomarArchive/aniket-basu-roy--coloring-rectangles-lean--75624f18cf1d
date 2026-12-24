module

public import RectRound.ApproxRates
public import RectRound.Eliminate
public import RectRound.Phase

@[expose] public section

/-!
# A rational complementary solution for horizontal slices

There are finitely many possible tight-set choices. One choice works with
arbitrarily small slack. Rational Fourier–Motzkin elimination on its closed
linear system removes the slack. Heights need no discretization here.
-/
noncomputable section
namespace RectRound
namespace Rates
open Finset Classical LP
variable {n : ℕ}

private theorem frequent_choice {I : Type} [Fintype I] (P : I → ℚ → Prop)
    (h : Often fun δ => ∃ i, P i δ) : ∃ i, Often (P i) := by
  by_contra! hn
  unfold Often at hn
  push_neg at hn
  choose ε he bad using hn
  have ne : (univ : Finset I).Nonempty := by
    obtain ⟨_,_,_,i,_⟩ := h 1 zero_lt_one
    exact ⟨i,mem_univ i⟩
  obtain ⟨i,_,hi⟩ := univ.exists_min_image ε ne
  obtain ⟨δ,hδ,e,j,hj⟩ := h (ε i) (he i)
  exact bad j δ hδ (e.trans (hi j (mem_univ j))) hj

abbrev Branch (n : ℕ) := Fin n → Finset (Fin n)

def Pattern (Q : Sys n) (f : Branch n) (δ : ℚ) (w : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i A, Q i A → 1 ≤ (∑ j ∈ A, w j) + n * δ) ∧
    (∀ i, if f i = ∅ then w i ≤ 0 else (∑ j ∈ f i, w j) ≤ 1)

private theorem branch (Q : Sys n) (self : ∀ i A, Q i A → i ∈ A) :
    ∃ f : Branch n, (∀ i, f i ≠ ∅ → Q i (f i)) ∧
      Often fun δ => ∃ w, Pattern Q f δ w := by
  have h : Often fun δ => ∃ f : Branch n, (∀ i, f i ≠ ∅ → Q i (f i)) ∧
      ∃ w, Pattern Q f δ w := by
    intro ε he
    obtain ⟨δ,hδ,e,w,nn,lo,hi⟩ := approximate Q self ε he
    have pick (i : Fin n) : ∃ A : Finset (Fin n), (A ≠ ∅ → Q i A) ∧
        (if A = ∅ then w i ≤ 0 else (∑ j ∈ A, w j) ≤ 1) := by
      by_cases hp : 0 < w i
      · obtain ⟨A,ha,hb⟩ := hi i hp
        exact ⟨A,fun _ => ha,by rwa [if_neg (nonempty_iff_ne_empty.mp ⟨i,self i A ha⟩)]⟩
      · exact ⟨∅,by simp,by simpa using le_of_not_gt hp⟩
    choose f valid bound using pick
    exact ⟨δ,hδ,e,f,valid,w,nn,lo,bound⟩
  obtain ⟨f,hf⟩ := frequent_choice _ h
  obtain ⟨_,_,_,good,_⟩ := hf 1 zero_lt_one
  refine ⟨f,good,?_⟩
  intro ε he
  obtain ⟨δ,hδ,e,_,rest⟩ := hf ε he
  exact ⟨δ,hδ,e,rest⟩

private def neg (i : Fin n) : Row (Fin n) := ⟨fun j => if j = i then -1 else 0,0,0⟩
private def below (A : Finset (Fin n)) : Row (Fin n) :=
  ⟨fun j => if j ∈ A then -1 else 0,-1,n⟩
private def above (f : Branch n) (i : Fin n) : Row (Fin n) :=
  if f i = ∅ then ⟨fun j => if j = i then 1 else 0,0,0⟩
  else ⟨fun j => if j ∈ f i then 1 else 0,1,0⟩

private def rows (Q : Sys n) (f : Branch n) : Finset (Row (Fin n)) :=
  (univ.image neg ∪ (univ.filter fun A => ∃ i, Q i A).image below) ∪
    univ.image (above f)

private theorem rows_iff (Q : Sys n) (f : Branch n) (δ : ℚ) (w : Fin n → ℚ) :
    (∀ r ∈ rows Q f, (∑ j, r.c j * w j) ≤ r.b + r.d * δ) ↔ Pattern Q f δ w := by
  have bn (i : Fin n) :
      ((∑ j, (neg i).c j * w j) ≤ (neg i).b + (neg i).d * δ) ↔ 0 ≤ w i := by
    simp [neg,ite_mul]
  have bl (A : Finset (Fin n)) :
      ((∑ j, (below A).c j * w j) ≤ (below A).b + (below A).d * δ) ↔
        1 ≤ (∑ j ∈ A, w j) + n * δ := by
    simp only [below,ite_mul,neg_one_mul,zero_mul,sum_ite_mem,univ_inter,sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have bu (i : Fin n) :
      ((∑ j, (above f i).c j * w j) ≤ (above f i).b + (above f i).d * δ) ↔
        (if f i = ∅ then w i ≤ 0 else (∑ j ∈ f i, w j) ≤ 1) := by
    by_cases h : f i = ∅ <;> simp [above,h,ite_mul,sum_ite_mem]
  simp only [rows,forall_mem_union,forall_mem_image, mem_filter,true_and,mem_univ,true_implies,
    bn,bl,bu, Pattern]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,fun i A h => b ⟨i,h⟩,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,fun A h => h.elim fun i hi => b i A hi⟩,c⟩

theorem complementary (Q : Sys n) (self : ∀ i A, Q i A → i ∈ A) :
    ∃ w : Fin n → ℚ, (∀ i, 0 ≤ w i) ∧ (∀ i A, Q i A → 1 ≤ ∑ j ∈ A, w j) ∧
      (∀ i, 0 < w i → ∃ A, Q i A ∧ (∑ j ∈ A, w j) = 1) := by
  obtain ⟨f,good,hf⟩ := branch Q self
  have h : Often fun δ => ∃ w : Fin n → ℚ, ∀ r ∈ rows Q f,
      (∑ j, r.c j * w j) ≤ r.b + r.d * δ := by
    intro ε he
    obtain ⟨δ,hδ,e,w,hw⟩ := hf ε he
    exact ⟨δ,hδ,e,w,(rows_iff _ _ _ _).mpr hw⟩
  obtain ⟨w,hw⟩ := exact_rows (rows Q f) h
  obtain ⟨nn,lo,hi⟩ := (rows_iff Q f 0 w).mp (by simpa using hw)
  simp only [mul_zero,add_zero] at lo
  refine ⟨w,nn,lo,?_⟩
  intro i hp
  specialize hi i
  split at hi
  · exact (not_le_of_gt hp hi).elim
  · rename_i e
    exact ⟨f i,good i e,hi.antisymm (lo _ _ (good i e))⟩

end Rates

open Finset Classical ColoringRectangles.Compression

theorem ready {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α) : Ready R := by
  intro U
  let hit := fun i y j => ∃ x, (R i).atPoint x y ∧ (R j).atPoint x y
  let Q : Rates.Sys n := fun i A => i ∈ U ∧ ∃ y,
    (R i).bottom ≤ y ∧ y ≤ (R i).top ∧ A = U.filter (hit i y)
  have self (i A) (ha : Q i A) : i ∈ A := by
    obtain ⟨hi,y,a,b,rfl⟩ := ha
    have h : (R i).atPoint (R i).left y := ⟨⟨le_rfl,(R i).widthOK⟩,a,b⟩
    exact mem_filter.mpr ⟨hi,_,h,h⟩
  obtain ⟨w,nn,cover,tight⟩ := Rates.complementary Q self
  refine ⟨w,nn,fun i hp => ?_,?_,?_⟩
  · obtain ⟨_,ha,_⟩ := tight i hp
    exact ha.1
  · intro i _ hp
    obtain ⟨_,⟨_,y,a,b,rfl⟩,eq⟩ := tight i hp
    refine ⟨y,a,b,?_⟩
    rw [sum_filter] at eq
    exact eq.le
  · intro i hi y hy
    have h := cover i _ ⟨hi,y,hy.1,hy.2,rfl⟩
    rw [sum_filter] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      fun j _ _ => by split <;> first | exact nn j | exact le_rfl)

end RectRound
