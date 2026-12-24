module

public import ColoringRectangles.Main

@[expose] public section

/-!
# Signature and boundary checks

These tests exercise the public result independently of all the
intermediate APIs. The only inputs in the generic check are an order,
a finite family of closed rectangles, and a bound on its clique number.
-/
namespace ColoringRectangles.Checks
open Compression
universe u

example {α : Type u} [LE α] {n w : Nat}
    (tr : ∀ ⦃a b c : α⦄, a ≤ b → b ≤ c → a ≤ c)
    (tot : ∀ a b : α, a ≤ b ∨ b ≤ a)
    (R : Fin n → Rect α) (h : CliqueAtMost R w) :
    ∃ c : Fin n → Fin (59468570*w / 5963),
      ∀ i j, i ≠ j → (R i).meets (R j) → c i ≠ c j := by
  obtain ⟨c,hc⟩ := ordinaryColoring tr tot R h
  refine ⟨c,?_⟩
  rintro i j ne ⟨x,y,hi,hj⟩ eq
  exact ne (hc i j x y hi hj eq)

example (R : Fin 0 → Rect Nat) :
    ∃ c : Fin 0 → Fin 0, ∀ i j x y,
      (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j := by
  have bound : CliqueAtMost R 0 := by
    rintro ⟨f,_⟩
    exact Fin.elim0 (f 0)
  exact ordinaryColoring (fun _ _ _ => Nat.le_trans) Nat.le_total R bound

def point : Rect Nat := ⟨1,1,1,1,by decide,by decide⟩
def lower : Rect Nat := ⟨0,1,0,1,by decide,by decide⟩
def upper : Rect Nat := ⟨1,2,1,2,by decide,by decide⟩

/-- Two vertices remain different even if they have the very same geometry. -/
theorem pair (R : Fin 2 → Rect Nat) (h : (R 0).meets (R 1)) :
    ∃ c : Fin 2 → Fin (59468570*2 / 5963), c 0 ≠ c 1 ∧
       ∀ i j x y, (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j := by
  have bound : CliqueAtMost R 2 := by
    rintro ⟨f,inj,_⟩
    have ne : ∀ i j, i ≠ j → f i ≠ f j := fun i j n e => n (inj i j e)
    have a := ne 0 1 (by decide)
    have b := ne 0 2 (by decide)
    have d := ne 1 2 (by decide)
    omega
  obtain ⟨c,hc⟩ := ordinaryColoring (fun _ _ _ => Nat.le_trans) Nat.le_total R bound
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨c, fun eq => (by decide : (0 : Fin 2) ≠ 1) (hc 0 1 x y hx hy eq), hc⟩

example : ∃ c : Fin 2 → Fin (59468570*2 / 5963), c 0 ≠ c 1 := by
  obtain ⟨c,h,_⟩ := pair (fun _ => point) ⟨1,1,by simp [point,Rect.atPoint], by simp [point,Rect.atPoint]⟩
  exact ⟨c,h⟩

/-- Only the common corner (1,1) belongs to both closed squares. -/
example : ∃ c : Fin 2 → Fin (59468570*2 / 5963), c 0 ≠ c 1 := by
  let R := fun i : Fin 2 => if i=0 then lower else upper
  have h : (R 0).meets (R 1) := by
    refine ⟨1,1,?_⟩
    simp [R,Rect.atPoint,lower,upper]
  obtain ⟨c,hc,_⟩ := pair R h
  exact ⟨c,hc⟩

end ColoringRectangles.Checks
