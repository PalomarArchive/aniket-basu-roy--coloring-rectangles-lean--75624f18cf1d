module

public import RectRound.Cubical
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import RectRound.Fraction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Approximate complementary rates in a finite system of sets

For each index i there is a finite collection of requests A containing i.
Every request should have mass at least one, and a positive rate at i
requires some request of i to have mass at most one. On a cubical grid the
second condition can be imposed exactly, with slack only in the first.
-/
noncomputable section
namespace RectRound.Rates
open Finset Grid Classical
variable {n : ℕ}
abbrev Sys (n : ℕ) := Fin n → Finset (Fin n) → Prop

def Under (Q : Sys n) (N : ℕ) (i : Fin n) (x : Pt (Fin n)) :=
  x i = 0 ∨ (x i < N ∧ ∃ A, Q i A ∧ (∑ j ∈ A, x j) < N)

theorem lattice (Q : Sys n) (self : ∀ i A, Q i A → i ∈ A) {N : ℕ} (hp : 0 < N) :
    ∃ x : Pt (Fin n), (∀ i A, Q i A → N ≤ (∑ j ∈ A, x j) + n) ∧
      (∀ i, 0 < x i → ∃ A, Q i A ∧ (∑ j ∈ A, x j) ≤ N) := by
  let g := fun i x => if Under Q N i x then (1 : ZMod 2) else 0
  have low (i x) (h : x i = 0) : g i x = 1 := by simp [g,Under,h]
  have high (i x) (h : x i = N) : g i x = 0 := by simp [g,Under,h,hp.ne']
  obtain ⟨x,_,both⟩ := cube N g low high
  have alt (i : Fin n) : (∃ y, Face univ x y ∧ Under Q N i y) ∧
      (∃ z, Face univ x z ∧ ¬ Under Q N i z) := by
    obtain ⟨y,z,hy,hz,ne⟩ := both i
    by_cases a : Under Q N i y
    · refine ⟨⟨y,hy,a⟩,z,hz,fun b => ne ?_⟩
      simp [g,a,b]
    · refine ⟨⟨z,hz,?_⟩,y,hy,a⟩
      exact Classical.byContradiction fun hb => ne (by simp [g,a,hb])
  refine ⟨x,?_,?_⟩
  · intro i A ha
    obtain ⟨z,hz,h⟩ := (alt i).2
    have b : N ≤ ∑ j ∈ A, z j := by
      by_cases e : z i < N
      · exact le_of_not_gt fun bad => h (.inr ⟨e,A,ha,bad⟩)
      · exact (le_of_not_gt e).trans (single_le_sum (f := z) (fun _ _ => Nat.zero_le _)
          (self i A ha))
    calc N ≤ ∑ j ∈ A, z j := b
         _ ≤ ∑ j ∈ A, (x j + 1) := sum_le_sum fun j _ => by simpa using (hz j).2
         _ = (∑ j ∈ A, x j) + A.card := by simp [sum_add_distrib]
         _ ≤ _ := Nat.add_le_add_left (by simpa using A.card_le_univ) _
  · intro i hp'
    obtain ⟨y,hy,h⟩ := (alt i).1
    obtain ⟨_,A,ha,b⟩ := h.resolve_left (hp'.trans_le (hy i).1).ne'
    exact ⟨A,ha,(sum_le_sum fun j _ => (hy j).1).trans b.le⟩

def Slack (Q : Sys n) (δ : ℚ) (w : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i A, Q i A → 1 ≤ (∑ j ∈ A, w j) + n * δ) ∧
  (∀ i, 0 < w i → ∃ A, Q i A ∧ (∑ j ∈ A, w j) ≤ 1)

private theorem sum_div (A : Finset (Fin n)) (f : Fin n → ℚ) (u : ℚ) :
    (∑ j ∈ A, f j) / u = ∑ j ∈ A, f j / u := by simp only [div_eq_mul_inv, sum_mul]

theorem approximate (Q : Sys n) (self : ∀ i A, Q i A → i ∈ A)
    (ε : ℚ) (he : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ ε ∧ ∃ w, Slack Q δ w := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  have hp : (0:ℚ) < N := lt_trans (by positivity) hN
  obtain ⟨x,hx,hs⟩ := lattice Q self (N := N) (by exact_mod_cast hp)
  refine ⟨1 / N, by positivity, ((div_le_iff₀ hp).2 ?_),fun j => (x j : ℚ) / N,
    fun i => by positivity,?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ he).1 hN).le
  · intro i A ha
    rw [← sum_div,← mul_div_assoc,mul_one,← add_div,le_div_iff₀ hp,one_mul]
    exact_mod_cast hx i A ha
  · intro i hi
    rw [lt_div_iff₀ hp,zero_mul] at hi
    obtain ⟨A,ha,h⟩ := hs i (by exact_mod_cast hi)
    refine ⟨A,ha,?_⟩
    rw [← sum_div,div_le_iff₀ hp,one_mul]
    exact_mod_cast h

end RectRound.Rates
