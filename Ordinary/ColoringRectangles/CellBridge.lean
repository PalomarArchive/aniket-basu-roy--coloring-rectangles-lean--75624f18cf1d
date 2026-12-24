module

public import ColoringRectangles.WitnessBridge
public import ColoringRectangles.Corners

@[expose] public section

/-!
# Single-cell point loads from the first-scale selection

The main grid is measured in units W/4. A cell of length a (in these
units) has physical length W*a/4. The thin grid uses W/8. If W < 8 no
positive-size source passes the thin load test.
-/

namespace ColoringRectangles.CellBridge
open Geometry Totals WitnessBridge
noncomputable section

theorem monotone {α : Type} {L L' : List α} (sub : L.Sublist L') (p : α → Prop) :
    count L p ≤ Witness.tally p L' := by
  classical
  rw [count_eq]
  exact (sub.filter fun i => decide (p i)).length_le

theorem width {a W h : Nat} (wh : W=2^h) (ha : Corners.allowed a) :
    ∃ k : Nat, W*a = 2^k*4 := by
  rcases ha with h4|h8|h16|h32|h64
  · exact ⟨h,by rw [h4,wh]⟩
  · exact ⟨h+1,by rw [h8,wh,Nat.pow_add,Nat.mul_assoc]⟩
  · exact ⟨h+2,by rw [h16,wh,Nat.pow_add,Nat.mul_assoc]⟩
  · exact ⟨h+3,by rw [h32,wh,Nat.pow_add,Nat.mul_assoc]⟩
  · exact ⟨h+4,by rw [h64,wh,Nat.pow_add,Nat.mul_assoc]⟩

theorem scaledCell {l w m u : Nat} {k : Int} (pm : 0 < m)
    (h : w = u*m) (he : (m:Int)*l/w = k) : l/u = k.toNat := by
  have pos : 0 < (m:Int) := by omega
  rw [h,Int.natCast_mul,Int.mul_comm (m:Int),Int.mul_ediv_mul_of_pos_left _ _ pos,
    ← Int.natCast_ediv] at he
  exact congrArg Int.toNat he

theorem single {α : Type} (F : WitnessBridge.Family α) {L : List α} (P : α → Geometry.Placed)
    (sub : L.Sublist F.L) (rect : ∀ i ∈ F.L, (P i).rect = F.R i)
    (pos : ∀ i ∈ F.L, 0 < (P i).size) (init : ∀ i ∈ F.L, F.r i ≤ (P i).size)
    (neg : ∀ i ∈ F.L, (P i).sign = false → F.r i < (P i).size)
    {W h : Nat} (wh : W = 2^h) :
    Corners.SingleCell L P (fun i => (F.lab i : Int)) W := by
  have pw : 0 < W := by rw [wh]; exact Nat.pow_pos (by decide)
  constructor
  · intro c allowed x v
    obtain ⟨k,hk⟩ := width wh allowed
    let p := fun i => (P i).rect.atPoint x v ∧ Corners.projects W (F.lab i) (P i) c
    have bound : Witness.tally p F.L < 16*2^k := by
      apply Witness.initialDepth F.init F.dep (c:=c.2.toNat) (x:=x) (v:=v) (k:=k) rfl
      rintro i hi ⟨pt,load,cell⟩
      rw [rect i hi] at pt
      refine ⟨?_,pt,?_⟩
      · have pc : 0 < (c.1:Int) := by
          unfold Corners.allowed at allowed
          omega
        rw [Window.nested _ _ _ (by omega) pc,← Int.natCast_mul] at cell
        exact scaledCell (by decide : 0 < 4) hk cell
      · have le := init i hi
        have s := pos i hi
        rw [hk] at load
        cases e : (P i).sign
        · have lt := neg i hi e
          simp [Corners.load,e] at load
          omega
        · simp [Corners.load,e] at load
          omega
    have m := monotone sub p
    change 4 * count L p ≤ _
    rw [Nat.mul_assoc,hk]
    omega
  · intro k x v
    let p := fun i => (P i).rect.atPoint x v ∧ 2*Corners.load (P i) ≤ W ∧ 8*(F.lab i:Int)/W = k
    have m := monotone sub p
    change 8 * count L p ≤ _
    by_cases big : 3 ≤ h
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le big
      have eqn : W = 2^j*8 := by
        rw [wh,hj,Nat.add_comm 3,Nat.pow_add]
      have bound : Witness.tally p F.L < 16*2^j := by
        apply Witness.initialDepth F.init F.dep (c:=k.toNat) (x:=x) (v:=v) (k:=j) rfl
        rintro i hi ⟨pt,load,cell⟩
        rw [rect i hi] at pt
        refine ⟨scaledCell (by decide : 0 < 8) eqn cell,pt,?_⟩
        have le := init i hi
        have s := pos i hi
        rw [eqn] at load
        cases e : (P i).sign
        · have lt := neg i hi e
          simp [Corners.load,e] at load
          omega
        · simp [Corners.load,e] at load
          omega
      omega
    · have tiny : W < 8 := by
        have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (show h < 3 by omega)
        rw [wh]
        exact ht
      by_cases any : 0 < Witness.tally p F.L
      · obtain ⟨i,hi,_,load,_⟩ := Witness.tally_pos.mp any
        have := pos i hi
        unfold Corners.load at load
        split at load <;> omega
      · omega

end
end ColoringRectangles.CellBridge

