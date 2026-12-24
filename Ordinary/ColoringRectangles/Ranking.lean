module

public import ColoringRectangles.Geometry

@[expose] public section

/-!
# Tie-breaking for closed natural-coordinate rectangles

Map each coordinate to a block of length 2n+1. The n starts precede
the n ends. The distinguished point at offset n retains every closed
incidence, even at a shared endpoint or in a degenerate interval.
Integer division projects every new incidence back to an old one.
The list indices are unchanged.
-/
namespace ColoringRectangles.Ranking
open Layer Geometry
variable {n w : Nat}

def center (n x : Nat) := (2*n+1)*x+n

def separate (R : Fin n → Rect) (i : Fin n) : Rect where
  left := (2*n+1)*(R i).left + i.val
  right := (2*n+1)*(R i).right + (n+i.val)
  bottom := (2*n+1)*(R i).bottom + i.val
  top := (2*n+1)*(R i).top + (n+i.val)
  widthOK := Nat.add_le_add (Nat.mul_le_mul_left _ (R i).widthOK) (by omega)
  heightOK := Nat.add_le_add (Nat.mul_le_mul_left _ (R i).heightOK) (by omega)

private theorem different {a b x y m : Nat} (ha : a < m) (hb : b < m) (ne : a ≠ b) :
    m*x+a ≠ m*y+b := by
  intro he
  have rem := congrArg (fun z => z % m) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at rem
  exact ne rem

theorem ranked (R : Fin n → Rect) {i j : Fin n} (ne : i ≠ j) :
    RankedPair (separate R i) (separate R j) := by
  have neq : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  unfold RankedPair
  simp only [separate]
  exact ⟨different (by omega) (by omega) neq, different (by omega) (by omega) (by omega),
    different (by omega) (by omega) neq, different (by omega) (by omega) (by omega)⟩

theorem liftPoint {R : Fin n → Rect} {i : Fin n} {x y : Nat} (h : (R i).atPoint x y) :
    (separate R i).atPoint (center n x) (center n y) := by
  obtain ⟨⟨l,r⟩,b,t⟩ := h
  exact ⟨⟨Nat.add_le_add (Nat.mul_le_mul_left _ l) (by omega),
          Nat.add_le_add (Nat.mul_le_mul_left _ r) (by omega)⟩,
          Nat.add_le_add (Nat.mul_le_mul_left _ b) (by omega),
          Nat.add_le_add (Nat.mul_le_mul_left _ t) (by omega)⟩

private theorem project {i : Fin n} {x a b : Nat}
    (lo : (2*n+1)*a+i.val ≤ x) (hi : x ≤ (2*n+1)*b+(n+i.val)) :
    a ≤ x/(2*n+1) ∧ x/(2*n+1) ≤ b := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*n+1)).mpr
    rw [Nat.mul_comm]
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n+1)).mpr
    rw [Nat.succ_mul,Nat.mul_comm b]
    omega

theorem dropPoint {R : Fin n → Rect} {i : Fin n} {x y : Nat}
    (h : (separate R i).atPoint x y) : (R i).atPoint (x/(2*n+1)) (y/(2*n+1)) :=
  ⟨project (i:=i) h.1.1 h.1.2,project (i:=i) h.2.1 h.2.2⟩

theorem depth {R : Fin n → Rect} (hd : DepthAtMost R w) : DepthAtMost (separate R) w :=
  fun _ _ f h => hd _ _ f (fun a => dropPoint (h a))

theorem depth_iff {R : Fin n → Rect} : DepthAtMost (separate R) w ↔ DepthAtMost R w :=
  ⟨fun hd _ _ f h => hd _ _ f (fun a => liftPoint (h a)),depth⟩

theorem meet_iff (R : Fin n → Rect) (i j : Fin n) :
    Meet (separate R i) (separate R j) ↔ Meet (R i) (R j) := by
  constructor
  · rintro ⟨x,y,a,b⟩
    exact ⟨_,_,dropPoint a,dropPoint b⟩
  · rintro ⟨x,y,a,b⟩
    exact ⟨_,_,liftPoint a,liftPoint b⟩

end ColoringRectangles.Ranking
