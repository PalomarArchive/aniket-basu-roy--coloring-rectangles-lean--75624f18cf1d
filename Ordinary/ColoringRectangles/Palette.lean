module

public import ColoringRectangles.Assignment

@[expose] public section

/-!
# The actual placements obey the palette bounds

The sweep uses signed slot indices. Before converting the left endpoints
to naturals, we establish a two-width left margin by induction through
strictly larger supporters. This rules out any truncation at the origin.
-/
namespace ColoringRectangles.Palette
open Geometry WitnessBridge Execution Totals Charge
open Classical
noncomputable section
variable {α : Type} {F : Family α} {P : α → Placed} {i : α}

theorem hitOfPromotion (a : Alignment F P) (d : Decisions F P)
    (hi : i ∈ F.L) (prom : F.r i < (P i).size) :
    ∃ k ∈ F.L, ∃ e, hit F i (P i).sign (P i).size (P k) e := by
  have b : (P i).base = false := by
    cases eq : (P i).base
    · rfl
    · exact False.elim (Nat.ne_of_lt prom ((a.base i hi).mp eq))
  have test := d.promote i hi b
  have pos : 0 < theta (P i).sign := by unfold theta; split <;> decide
  have gt := Nat.lt_of_lt_of_le (Nat.mul_pos pos (a.positive hi)) test
  by_cases yes : ∃ k ∈ F.L, ∃ e, hit F i (P i).sign (P i).size (P k) e
  · exact yes
  have empty : load F P i (P i).sign (P i).size ≤ total F.L (fun _ => 0) := by
    apply total_mono
    intro k hk
    have h : ∀ e, ¬hit F i (P i).sign (P i).size (P k) e :=
      fun e hit => yes ⟨k,hk,e,hit⟩
    rw [neg (h false),neg (h true)]; decide
  rw [total_const,Nat.mul_zero] at empty
  omega

/-- An offset cell in the triggering window lies entirely inside
the chosen supporter. This statement is over the integers. -/
theorem nested {s : Placed} {W r : Nat} (pr : 0 < r)
    (eq : s.size = r*W) {q : Int} (idx : s.slot = q/r) :
    s.start ≤ q*W ∧ q*W+W ≤ s.start+s.size := by
  have rpos : (0:Int) < r := by omega
  have b : q < (q / (r:Int)+1)*r := (Int.ediv_lt_iff_lt_mul rpos).mp (by omega)
  have bottom := Int.ediv_mul_le q (Int.ne_of_gt rpos)
  have top : q+1 ≤ (q / (r:Int))*r+r := by rw [Int.add_mul,Int.one_mul] at b; omega
  have lo := Int.mul_le_mul_of_nonneg_right bottom (show (0:Int) ≤ W by omega)
  have up := Int.mul_le_mul_of_nonneg_right top (show (0:Int) ≤ W by omega)
  rw [Int.add_mul,Int.one_mul,Int.add_mul] at up
  rw [Placed.start,idx,eq,Int.natCast_mul,← Int.mul_assoc]
  exact ⟨lo,up⟩

theorem offset (a : Alignment F P) (hi : i ∈ F.L) :
    (P i).start = (Witness.start (F.lab i) (P i).size : Int) +
      (if (P i).sign then 2 else -2)*(P i).size := by
  rw [Placed.start,Placed.slot,Int.add_mul,a.cell i hi]
  unfold cell Witness.start
  rw [Int.natCast_mul]


theorem window (a : Alignment F P) (d : Decisions F P) (hi : i ∈ F.L)
    (prom : F.r i < (P i).size) :
    ∃ k ∈ F.L, (8*(P i).size ≤ (P k).size ∨
        (4*(P i).size ≤ (P k).size ∧ F.r k < (P k).size)) ∧
      ∃ u : Int, (P k).start ≤ u ∧ u+(P i).size ≤ (P k).start+(P k).size ∧
        (((P i).sign = true ∧ (Witness.start (F.lab i) (P i).size : Int) ≤ u+4*(P i).size ∧
           u ≤ (Witness.start (F.lab i) (P i).size : Int)+(P i).size) ∨
         ((P i).sign = false ∧ (Witness.start (F.lab i) (P i).size : Int) ≤ u+(P i).size ∧
           u ≤ (Witness.start (F.lab i) (P i).size : Int)+4*(P i).size)) := by
  obtain ⟨k,hk,e,_,r,eq,large,mem⟩ := hitOfPromotion a d hi prom
  obtain ⟨j,hj,hj',idx⟩ := Window.inBins.mp mem
  simp only [Int.natCast_zero,Int.zero_add] at idx
  have ⟨lo,up⟩ := nested (by omega) eq idx
  refine ⟨k,hk,?_,_,lo,up,?_⟩
  · rcases large with ge|⟨ge,b,_⟩
    · left; rw [eq]; exact Nat.mul_le_mul_right _ ge
    · right
      have ne : F.r k ≠ (P k).size := by
        intro he
        have := (a.base k hk).mpr he
        simp [b] at this
      exact ⟨by rw [eq]; exact Nat.mul_le_mul_right _ ge,
        Nat.lt_of_le_of_ne (a.init k hk) ne⟩
  · have w : (0:Int) ≤ (P i).size := by omega
    have jl := Int.mul_le_mul_of_nonneg_right hj w
    have ju := Int.mul_le_mul_of_nonneg_right hj' w
    rw [Int.neg_mul,Int.one_mul] at jl
    unfold cell Witness.start
    rw [Int.natCast_mul,Int.sub_mul]
    cases (P i).sign <;> simp [dir,Int.neg_mul] <;> omega


/-- At the left endpoint a uniform margin of two widths suffices.
A largest violator must be promoted, and a supporter at least four
times larger has enough room even after the maximal six-width shift. -/
theorem leftMargin (a : Alignment F P) (d : Decisions F P) (hi : i ∈ F.L) :
    2*((P i).size : Int) ≤ (P i).start := by
  by_cases done : 2*((P i).size : Int) ≤ (P i).start
  · exact done
  have bad : ∃ j ∈ F.L, (P j).start < 2*((P j).size : Int) := ⟨i,hi,by omega⟩
  obtain ⟨j,hj,small,maximal⟩ := Witness.extreme (fun j k => (P k).size ≤ (P j).size)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ u v => Nat.le_trans v u) bad
  have off := offset a hj
  cases sign : (P j).sign
  · have prom := a.negative hj sign
    obtain ⟨k,hk,scale,u,lo,_,cases'⟩ := window a d hj prom
    have margin : 2*((P k).size : Int) ≤ (P k).start := by
      by_cases bad' : (P k).start < 2*((P k).size : Int)
      · have := maximal k hk bad'
        omega
      · omega
    simp only [sign,Bool.false_eq_true,if_false,Int.neg_mul] at off
    omega
  · rw [sign,if_pos rfl] at off
    omega

theorem nonneg (a : Alignment F P) (d : Decisions F P) (hi : i ∈ F.L) :
    0 ≤ (P i).start := by
  have := leftMargin a d hi
  omega


theorem shifted (a : Alignment F P) (d : Decisions F P) :
    Witness.Shifted F.L F.lab F.r (fun i => (P i).size) (fun i => (P i).start.toNat) := by
  refine ⟨fun _ hi => a.dyadic hi,a.init,?_⟩
  intro j hj
  have off := offset a hj
  have nn := nonneg a d hj
  cases sign : (P j).sign
  · have prom := a.negative hj sign
    simp only [sign,Bool.false_eq_true,if_false,Int.neg_mul] at off
    omega
  · rw [sign,if_pos rfl] at off
    omega

theorem supported (a : Alignment F P) (d : Decisions F P) :
    Witness.Supported F.L F.lab F.r (fun i => (P i).size) (fun i => (P i).start.toNat) := by
  simp only [Witness.Supported]
  intro j hj prom
  obtain ⟨k,hk,scale,u,lo,up,opts⟩ := window a d hj prom
  have nn := nonneg a d hk
  have nn' := nonneg a d hj
  have off := offset a hj
  refine ⟨k,hk,scale,u.toNat,by omega,by omega,?_⟩
  rcases opts with ⟨sign,_,_⟩|⟨sign,_,_⟩
  · rw [sign,if_pos rfl] at off
    omega
  · simp only [sign,Bool.false_eq_true,if_false,Int.neg_mul] at off
    omega

theorem palette (a : Alignment F P) (d : Decisions F P) {ω : Nat}
    (depth : ∀ x y, Totals.count F.L (fun i => (F.R i).atPoint x y) ≤ ω)
    (i : α) (hi : i ∈ F.L) :
    2 ≤ (P i).start.toNat ∧ (P i).start.toNat + (P i).size ≤ ω+2 := by
  apply Witness.palette F.labels F.init (shifted a d) (supported a d) _ i hi
  intro x y
  rw [Witness.tally_is_count]
  exact depth x y

theorem paletteDepth (a : Alignment F P) (d : Decisions F P)
    {c k W x v : Nat} (hw : W = 2^k) {p : α → Prop}
    (h : ∀ i ∈ F.L, p i → (F.R i).atPoint x v ∧ c*W ≤ (P i).start.toNat ∧
        (P i).start.toNat + (P i).size ≤ c*W+W) :
    Totals.count F.L p < 96*W := by
  rw [← Witness.tally_is_count]
  exact Witness.paletteDepth F.init (shifted a d) F.dep (c:=c) (x:=x) (v:=v) hw h

end
end ColoringRectangles.Palette
