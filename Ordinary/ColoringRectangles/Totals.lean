module

public import Std

@[expose] public section

/-!
# Finite incidence sums with multiplicity
The list positions are the occurrences of indexed rectangles. An indicator
is charged once per position even if there are many choices of witness.
-/
namespace ColoringRectangles.Totals
noncomputable section
open Classical
variable {α β : Type}

def ind (p : Prop) : Nat := if p then 1 else 0
def total (L : List α) (f : α → Nat) := (L.map f).sum
def count (L : List α) (p : α → Prop) := total L fun x => ind (p x)
def select (L : List α) (p : α → Prop) := L.filter (fun x => decide (p x))

@[simp] theorem member {x : α} {L : List α} {p : α → Prop} :
    x ∈ select L p ↔ x ∈ L ∧ p x := by simp [select]

theorem pos {p : Prop} (hp : p) : ind p = 1 := if_pos hp
theorem neg {p : Prop} (hp : ¬ p) : ind p = 0 := if_neg hp
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> decide
theorem mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [pos hp,pos (h hp)]; decide
  · rw [neg hp]; exact Nat.zero_le _

@[simp] theorem nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem cons (a : α) (L : List α) (f : α → Nat) :
    total (a::L) f = f a + total L f := by simp [total]
theorem total_mono {L : List α} {f g : α → Nat} (h : ∀ a ∈ L, f a ≤ g a) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem total_const (L : List α) (n : Nat) : total L (fun _ => n) = L.length*n := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_add (L : List α) (f g : α → Nat) :
    total L (fun a => f a + g a) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [cons,cons,cons,ih]; omega

theorem total_mul (L : List α) (n : Nat) (f : α → Nat) :
    total L (fun a => n * f a) = n * total L f := by
  induction L with
  | nil => simp
  | cons a l ih => rw [cons,ih,cons,Nat.mul_add]

theorem swap (L : List α) (U : List β) (f : α → β → Nat) :
    total L (fun a => total U (f a)) = total U (fun u => total L (fun a => f a u)) := by
  induction L with
  | nil => simp [total_const]
  | cons a l ih =>
    simp only [cons,ih]
    exact (total_add U _ _).symm

theorem atMost {L : List α} {x : α} (hx : x ∈ L) (f : α → Nat) : f x ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [cons]
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · have := ih hm; omega

theorem count_eq (L : List α) (p : α → Prop) : count L p = (select L p).length := by
  unfold count
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [cons,ih]
    by_cases h : p a <;> simp [ind,select,List.filter_cons,h,Nat.add_comm]

theorem count_mono {L : List α} {p q : α → Prop} (h : ∀ a ∈ L, p a → q a) :
    count L p ≤ count L q := total_mono fun a ha => mono (h a ha)

theorem cover {L : List α} {ks : List β} {p : α → Prop} (q : β → α → Prop)
    (h : ∀ a ∈ L, p a → ∃ k ∈ ks, q k a) :
    count L p ≤ total ks (fun k => count L (q k)) := by
  unfold count
  rw [swap ks L (fun k a => ind (q k a))]
  refine total_mono fun a ha => ?_
  by_cases hp : p a
  · obtain ⟨k,hk,hq⟩ := h a ha hp
    exact Nat.le_trans (mono (fun _ => hq)) (atMost hk (fun z => ind (q z a)))
  · rw [neg hp]; exact Nat.zero_le _

end
end ColoringRectangles.Totals
