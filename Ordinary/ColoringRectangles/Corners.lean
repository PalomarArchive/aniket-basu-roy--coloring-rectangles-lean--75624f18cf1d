module

public import ColoringRectangles.Geometry
public import ColoringRectangles.Totals
public import ColoringRectangles.Charge.Definitions
public import ColoringRectangles.Window

@[expose] public section

/-!
# Corner and mark budgets for one vertex of Lemma 12

The partner list only needs overlapping assigned slot intervals. Geometrically
disjoint and exempt pairs may occur. All costs are in half-edge units.
The hypotheses use depth in a single grid cell. The proof establishes
the union bound after duplicate and subcell elimination, the allocation
to diagonal corners, and the mark count including the ten far cells.
-/

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section

variable {α : Type} {L : List α} {P : α → Placed} {T S : Placed}

def small (i : Int) : List Bucket := [(4*(i-1),2),(4*i,2),(4*(i+1),2)]
def plus (i : Int) : Bucket := (4*i-8,4)
def allSmall (i : Int) := small i ++ [plus i,(4*i+8,2)]
def near (i : Int) : List Bucket := [2,4,8].flatMap fun u : Nat =>
  let v : Int := u
  [(4*v*(i/v-2),4*u),(4*v*(i/v+2),2*u)]
def boxes (i : Int) (wide diag : Bool) :=
  (if wide then allSmall i else small i) ++ (if diag then near i else [])

def allowed (n : Nat) := n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64
def ok (bs : List Bucket) := ∀ b ∈ bs, allowed (toCell b).1

theorem boxesOK (i : Int) (w d : Bool) : ok (boxes i w d) := by
  cases w <;> cases d <;>
    simp [boxes, near, allSmall, small, plus, ok, List.forall_mem_cons, allowed, toCell]

theorem markOK (i : Int) : ok (small i ++ [plus i]) := by
  simp [small,plus,ok,List.forall_mem_cons,allowed,toCell]

/-- An upper bound for eight times the initial scale. A negative assignment
is always promoted. A positive one may be a base assignment. -/
def load (S : Placed) : Nat := if S.sign then 8*S.size else 4*S.size

def projects (W : Nat) (lab : Int) (S : Placed) (c : Cell) : Prop :=
  load S ≤ W*c.1 ∧ (4*lab / W)/c.1 = c.2

/-- These are single-cell point bounds, with lengths measured in units of W/4
and W/8 respectively. No union estimate is assumed. -/
structure SingleCell (L : List α) (P : α → Placed) (lab : α → Int) (W : Nat) : Prop where
  main : ∀ (c : Cell), allowed c.1 → ∀ x y, 4 * count L (fun i =>
      (P i).rect.atPoint x y ∧ projects W (lab i) (P i) c) ≤ 16 * W * c.1
  thin : ∀ (k : Int) x y, 8 * count L (fun i =>
      (P i).rect.atPoint x y ∧ 2*load (P i) ≤ W ∧ 8*lab i / W = k) ≤ 16 * W

/-- The two scale restrictions are elementary consequences of dyadic sizes.
The labels are in their assigned cells before signed translation. -/
structure Aligned (T S : Placed) (lab : Int) : Prop where
  overlap : Overlap T S
  cellLo : S.cell*S.size ≤ lab
  cellHi : lab < (S.cell+1)*S.size
  smaller : S.size < T.size → (∃ u : Nat, T.size = u*S.size) ∧ 2*S.size ≤ T.size
  larger : T.size < S.size → S.size < 16*T.size →
    ∃ u ∈ [2,4,8], S.size = u*T.size

def Bounds (L : List α) (P : α → Placed) (T : Placed) :=
  0 < T.size ∧ ∃ lab : α → Int, (∀ i ∈ L, Aligned T (P i) (lab i)) ∧
    SingleCell L P lab T.size

private theorem subdiv {a b : Nat} (ha : allowed a) (hb : allowed b) (lt : a < b) :
    0 < (a:Int) ∧ 0 < (b:Int) / a ∧ (b:Int) = a * ((b:Int) / a) := by
  rcases ha with h|h|h|h|h <;> rcases hb with k|k|k|k|k <;>
    subst a <;> subst b <;> first | omega | decide

private theorem raised {W : Nat} {lab : Int} {c h : Cell}
    (hc : allowed c.1) (hh : allowed h.1) (inn : strictlyInside c h = true)
    (p : projects W lab S c) : projects W lab S h := by
  simp only [strictlyInside, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at inn
  obtain ⟨ha,hb,e⟩ := subdiv hc hh inn.1
  have f := fun (x : Int) => show x / h.1 = x / c.1 / ((h.1:Int) / c.1) by
    rw [Window.nested _ _ _ ha hb,← e]
  refine ⟨Nat.le_trans p.1 (Nat.mul_le_mul_left W (Nat.le_of_lt inn.1)),?_⟩
  rw [← inn.2, f, f ((c.1:Int)*c.2), p.2, Int.mul_ediv_cancel_left _ (by omega)]

private theorem maximal {W : Nat} {lab : Int} (cs : List Cell)
    (okc : ∀ c ∈ cs, allowed c.1) {c : Cell} (hc : c ∈ cs)
    (p : projects W lab S c) :
    ∃ h ∈ cs, cs.any (strictlyInside h) = false ∧ projects W lab S h := by
  suffices aux : ∀ k : Nat, ∀ a ∈ cs, 64 < a.1+k → projects W lab S a →
      ∃ h ∈ cs, cs.any (strictlyInside h) = false ∧ projects W lab S h from
    aux 65 c hc (by omega) p
  intro k
  induction k with
  | zero =>
    intro a ha n _
    have h := okc a ha
    unfold allowed at h
    omega
  | succ k ih =>
    intro a ha n u
    cases e : cs.any (strictlyInside a)
    · exact ⟨a,ha,e,u⟩
    obtain ⟨b,hb,h⟩ := List.any_eq_true.mp e
    have gt : b.1 > a.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    exact ih b hb (by omega) (raised (okc a ha) (okc b hb) h u)

end
end ColoringRectangles.Corners

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section
variable {α : Type} {L : List α} {P : α → Placed} {T S : Placed}
variable {lab : α → Int} {W : Nat}

def lies (W : Nat) (l : Int) (S : Placed) (bs : List Bucket) :=
  ∃ b ∈ bs, projects W l S (toCell b)

theorem unionBound (h : SingleCell L P lab W) {bs : List Bucket} (hok : ok bs)
    (x y : Nat) {p : α → Prop}
    (hp : ∀ i ∈ L, p i → lies W (lab i) (P i) bs) :
    4 * count L (fun i => (P i).rect.atPoint x y ∧ p i) ≤ depth bs * W := by
  let cs := (bs.map toCell).eraseDups
  let uses := fun (c : Cell) (i : α) => cs.any (strictlyInside c) = false ∧
    (P i).rect.atPoint x y ∧ projects W (lab i) (P i) c
  have okc : ∀ c ∈ cs, allowed c.1 := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ((Window.memDedup _ _).mp hc)
    exact hok b hb
  have hu : count L (fun i => (P i).rect.atPoint x y ∧ p i) ≤
      total cs (fun c => count L (uses c)) := by
    apply cover uses
    rintro i hi ⟨xy,u⟩
    obtain ⟨b,hb,pr⟩ := hp i hi u
    obtain ⟨c,hc,e,t⟩ := maximal cs okc
      ((Window.memDedup _ _).mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)) pr
    exact ⟨c,hc,e,xy,t⟩
  let width := fun c : Cell => if cs.any (strictlyInside c) then 0 else c.1
  let coeff := 16 * W
  have hv : 4 * total cs (fun c => count L (uses c)) ≤ coeff * total cs width := by
    rw [← total_mul,← total_mul]
    apply total_mono
    intro c hc
    cases he : cs.any (strictlyInside c)
    · exact Nat.le_trans (Nat.mul_le_mul_left 4
        (count_mono (fun i _ h' => h'.2))) (by
          simpa only [coeff,width,he,Bool.false_eq_true,if_false] using h.main c (okc c hc) x y)
    · simp only [count, uses, he, Bool.true_eq_false, false_and, ind, if_false, total_const, Nat.mul_zero, Nat.zero_le]
  apply Nat.le_trans (Nat.mul_le_mul_left 4 hu)
  apply Nat.le_trans hv
  change 16 * W * total cs width ≤ 16 * total cs width * W
  exact Nat.le_of_eq (by ac_rfl)

private theorem constrain {i s : Int} (w : Nat) (hw : 0 < w)
    (lo : i * w ≤ s) (hi : s < (i+1) * w) :
    s / w = i := by
  have pos : (0:Int) < w := by omega
  have h1 := (Int.le_ediv_iff_mul_le pos).mpr lo
  have h2 := (Int.ediv_lt_iff_lt_mul pos).mpr hi
  omega

end
end ColoringRectangles.Corners

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section
variable {T S : Placed} {l : Int}

private theorem quarter (l : Int) {W : Nat} (hw : 0 < W) :
    4*l / W / 4 = l / W := by
  rw [Window.nested _ _ _ (by omega) (by decide),Int.mul_comm 4 l]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by decide)

private theorem shifted (a : Aligned T S l) (hw : 0 < T.size) {u : Nat} (hu : 0 < u)
    (he : S.size = u*T.size) :
    S.slot = T.slot / u ∧ (4*l/T.size) / (4*(u:Int)) = S.cell := by
  have ov : Overlap S T := ⟨a.overlap.2,a.overlap.1⟩
  have nest := slotNested ov he
  have pos : (0:Int) < T.size := by omega
  have sp : 0 < S.size := by rw [he]; exact Nat.mul_pos hu hw
  unfold Placed.start at nest
  rw [he, Int.natCast_mul] at nest
  have lower : S.slot * u ≤ T.slot :=
    Int.le_of_mul_le_mul_right (by rw [Int.mul_assoc]; exact nest.1) pos
  have upper : T.slot + 1 ≤ (S.slot + 1) * u := by
    apply Int.le_of_mul_le_mul_right _ pos
    rw [Int.mul_assoc, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
    exact nest.2
  have e := constrain S.size sp a.cellLo a.cellHi
  rw [he,Int.natCast_mul,Int.mul_comm (u:Int)] at e
  refine ⟨(constrain u hu lower (by omega)).symm,?_⟩
  rw [← Window.nested _ 4 _ (by decide) (by omega),quarter l hw,
    Window.nested _ _ _ pos (by omega),e]

private theorem smallerRange (a : Aligned T S l) (lt : S.size < T.size) :
    T.slot*T.size - 2*(S.size:Int) ≤ l ∧
    l < T.slot*T.size + T.size + 2*(S.size:Int) := by
  obtain ⟨u,he⟩ := (a.smaller lt).1
  have nest := slotNested a.overlap he
  have lo := a.cellLo
  have hi := a.cellHi
  rw [Int.add_mul,Int.one_mul] at hi
  unfold Placed.start at nest
  unfold Placed.slot at nest ⊢
  rw [Int.add_mul S.cell] at nest
  cases e : S.sign <;> simp only [e, Bool.false_eq_true, if_true, if_false,
      Int.neg_mul] at nest <;> omega

private theorem inSmall (a : Aligned T S l) (hw : 0 < T.size) (lt : S.size < T.size) :
    lies T.size l S (small T.slot) := by
  have h := smallerRange a lt
  have hs := (a.smaller lt).2
  have pos : (0:Int) < T.size := by omega
  have left : T.slot - 1 ≤ l/T.size := by
    rw [Int.le_ediv_iff_mul_le pos,Int.sub_mul,Int.one_mul]
    omega
  have right : l/T.size < T.slot + 2 := by
    rw [Int.ediv_lt_iff_lt_mul pos, Int.add_mul]
    omega
  refine ⟨(4*(l/T.size),2),?_,?_,?_⟩
  · have h : l/T.size = T.slot - 1 ∨ l/T.size = T.slot ∨ l/T.size = T.slot + 1 := by omega
    rcases h with e|e|e <;> rw [e] <;> simp [small]
  · change load S ≤ T.size * 4
    unfold load
    split <;> omega
  · change 4*l/T.size/4 = 4*(l/T.size)/4
    rw [quarter l hw]; omega

private theorem positiveCell (a : Aligned T S l) (hw : 0 < T.size) {u : Nat}
    (hu : 0 < u) (he : S.size = u*T.size) (sg : S.sign = true) :
    projects T.size l S (toCell (4*(u:Int)*(T.slot/u - 2),4*u)) := by
  obtain ⟨e,f⟩ := shifted a hw hu he
  simp only [Placed.slot,sg,if_true] at e
  change S.cell + 2 = T.slot / u at e
  constructor
  · change load S ≤ T.size * (2*(4*u))
    simp only [load,sg,if_true,he]
    exact Nat.le_of_eq (by rw [show 8 = 2 * 4 by decide]; ac_rfl)
  · simp only [toCell,Int.natCast_mul, show ((2:Nat):Int) = 2 by rfl,show ((4:Nat):Int) = 4 by rfl]
    rw [Int.mul_comm 2 (4*(u:Int))]
    rw [← Window.nested _ (4*(u:Int)) 2 (by omega) (by decide),f,
      ← Window.nested _ (4*(u:Int)) 2 (by omega) (by decide),
      Int.mul_ediv_cancel_left _ (by omega)]
    omega

private theorem negativeCell (a : Aligned T S l) (hw : 0 < T.size) {u : Nat}
    (hu : 0 < u) (he : S.size = u*T.size) (sg : S.sign = false) :
    projects T.size l S (toCell (4*(u:Int)*(T.slot/u + 2),2*u)) := by
  obtain ⟨e,f⟩ := shifted a hw hu he
  simp only [Placed.slot,sg,Bool.false_eq_true,if_false] at e
  change S.cell + -2 = T.slot / u at e
  constructor
  · change load S ≤ T.size * (2*(2*u))
    simp only [load,sg,Bool.false_eq_true,if_false,he]
    exact Nat.le_of_eq (by rw [show 4 = 2 * 2 by decide]; ac_rfl)
  · simp only [toCell,Int.natCast_mul,show ((2:Nat):Int) = 2 by rfl,show ((4:Nat):Int) = 4 by rfl]
    rw [← Int.mul_assoc, show (2:Int)*2=4 by decide,f,
      Int.mul_ediv_cancel_left _ (by omega)]
    omega

end
end ColoringRectangles.Corners

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section
variable {T S : Placed} {l : Int}
variable {α : Type} {L : List α} {P : α → Placed} {lab : α → Int}

def band (T S : Placed) (wide diag : Bool) : Prop :=
  S.size < T.size ∨ (wide = true ∧ S.size = T.size) ∨
    (diag = true ∧ T.size < S.size ∧ S.size < 16*T.size)

def firstMark (T S : Placed) : Prop :=
  S.size < T.size ∨ (S.size = T.size ∧ S.sign = true)

private theorem eqPlus (a : Aligned T S l) (hw : 0 < T.size)
    (eq : S.size = T.size) (sg : S.sign = true) :
    projects T.size l S (toCell (plus T.slot)) := by
  have h := positiveCell a hw (u := 1) (by decide) (by simpa) sg
  rw [show plus T.slot = (4*((1:Nat):Int)*(T.slot/((1:Nat):Int) - 2),4*(1:Nat)) by
    apply Prod.ext <;> simp [plus] <;> omega]
  exact h

private theorem eqMinus (a : Aligned T S l) (hw : 0 < T.size)
    (eq : S.size = T.size) (sg : S.sign = false) :
    projects T.size l S (toCell (4*T.slot+8,2)) := by
  have h := negativeCell a hw (u := 1) (by decide) (by simpa) sg
  rw [show (4*T.slot+8,(2:Nat)) = (4*((1:Nat):Int)*(T.slot/((1:Nat):Int) + 2),2*(1:Nat)) by
    apply Prod.ext <;> simp <;> omega]
  exact h

theorem inBoxes (a : Aligned T S l) (hw : 0 < T.size)
    {w d : Bool} (h : band T S w d) : lies T.size l S (boxes T.slot w d) := by
  rcases h with lt|⟨rfl,eq⟩|⟨rfl,lt,prox⟩
  · obtain ⟨b,hb,hp⟩ := inSmall a hw lt
    refine ⟨b,List.mem_append.mpr (Or.inl ?_),hp⟩
    cases w
    · exact hb
    · exact List.mem_append.mpr (Or.inl hb)
  · cases sg : S.sign
    · exact ⟨_,by simp [boxes,allSmall],eqMinus a hw eq sg⟩
    · exact ⟨_,by simp [boxes,allSmall],eqPlus a hw eq sg⟩
  · obtain ⟨u,hu,he⟩ := a.larger lt prox
    have up : 0 < u := by simp at hu; omega
    cases sg : S.sign
    · refine ⟨_,List.mem_append.mpr (Or.inr ?_),negativeCell a hw up he sg⟩
      exact List.mem_flatMap.mpr ⟨u,hu,by simp⟩
    · refine ⟨_,List.mem_append.mpr (Or.inr ?_),positiveCell a hw up he sg⟩
      exact List.mem_flatMap.mpr ⟨u,hu,by simp⟩

theorem firstMarkBoxes (a : Aligned T S l) (hw : 0 < T.size)
    (h : firstMark T S) : lies T.size l S (small T.slot ++ [plus T.slot]) := by
  rcases h with lt|⟨eq,sg⟩
  · obtain ⟨b,hb,hp⟩ := inSmall a hw lt
    exact ⟨b,List.mem_append.mpr (Or.inl hb),hp⟩
  · exact ⟨_,by simp,eqPlus a hw eq sg⟩

private theorem farRange (a : Aligned T S l) (hw : 0 < T.size)
    (hf : 16*S.size ≤ T.size) :
    2 * load S ≤ T.size ∧ 8*T.slot - 1 ≤ 8*l/T.size ∧ 8*l/T.size < 8*T.slot + 9 := by
  have h := smallerRange a (by omega)
  have pos : (0:Int) < T.size := by omega
  refine ⟨?_,?_,?_⟩
  · unfold load; split <;> omega
  · rw [Int.le_ediv_iff_mul_le pos,Int.sub_mul,Int.one_mul,Int.mul_assoc]
    omega
  · rw [Int.ediv_lt_iff_lt_mul pos,Int.add_mul,Int.mul_assoc]
    omega

theorem farPoint (a : ∀ i ∈ L, Aligned T (P i) (lab i)) (hw : 0 < T.size)
    (h : SingleCell L P lab T.size) (x y : Nat) :
    count L (fun i => (P i).rect.atPoint x y ∧ 16*(P i).size ≤ T.size) ≤ 20*T.size := by
  let p := fun k : Nat => fun i : α => (P i).rect.atPoint x y ∧
    2 * load (P i) ≤ T.size ∧ 8 * lab i / T.size = 8*T.slot-1 + k
  have he : count L (fun i => (P i).rect.atPoint x y ∧ 16*(P i).size ≤ T.size) ≤
      total (List.range 10) (fun k => count L (p k)) := by
    apply cover p
    rintro i hi ⟨xy,far⟩
    have hh := farRange (a i hi) hw far
    refine ⟨(8*lab i/T.size - (8*T.slot-1)).toNat,List.mem_range.mpr (by omega),
      xy,hh.1,by omega⟩
  have f : total (List.range 10) (fun k => count L (p k)) ≤
      total (List.range 10) (fun _ => 2*T.size) := by
    apply total_mono
    intro k _
    have z : 8 * count L (p k) ≤ 16*T.size := h.thin (8*T.slot-1+k) x y
    omega
  rw [total_const,List.length_range] at f
  omega

end
end ColoringRectangles.Corners

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section
variable {T S : Placed}
variable {α : Type} {L : List α} {P : α → Placed} {lab : α → Int}

def cornerAt (T S : Placed) (x y : Bool) :=
  ind (Corner T.rect S.rect x y ∧ band T S true (x==y)) +
  ind (Corner T.rect S.rect x y ∧ band T S false (x==y))

theorem cornerLocal (T S : Placed) :
    cornerPart T S ≤ cornerAt T S false false + cornerAt T S true true +
      cornerAt T S false true + cornerAt T S true false := by
  rcases Nat.lt_trichotomy S.size T.size with h|h|h
  · have hc : bit (AnyCorner T.rect S.rect) ≤ incidences T.rect S.rect := by
      by_cases hh : AnyCorner T.rect S.rect
      · rw [show bit _ = 1 from if_pos hh]
        exact oneCornerBound hh
      · rw [show bit _ = 0 from if_neg hh]
        exact Nat.zero_le _
    unfold incidences at hc
    simp only [cornerPart,if_neg (show T.size ≠ S.size by omega),if_pos h]
    simp [cornerAt,band,h,show ∀ p, ind p = bit p from fun _ => rfl]
    omega
  · simp [cornerAt,band,cornerPart,h,incidences,ind,bit]
    omega
  · have hc : bit (Corner T.rect S.rect false false ∨ Corner T.rect S.rect true true) ≤
        bit (Corner T.rect S.rect false false) + bit (Corner T.rect S.rect true true) := by
      unfold bit; split <;> split <;> split <;> first | omega | simp_all
    have ne : T.size ≠ S.size := by omega
    have lt : ¬ S.size < T.size := by omega
    by_cases hf : S.size < 16*T.size
    · simp [cornerAt,band,cornerPart,ne,Ne.symm ne,lt,h,hf,
        show ∀ p, ind p = bit p from fun _ => rfl]
      omega
    · simp [cornerPart,ne,lt,hf,bit]

theorem cornerAtBound (a : ∀ i ∈ L, Aligned T (P i) (lab i)) (hw : 0 < T.size)
    (h : SingleCell L P lab T.size) (x y : Bool) :
    4 * total L (fun i => cornerAt T (P i) x y) ≤
    (depth (boxes T.slot true (x==y)) + depth (boxes T.slot false (x==y))) * T.size := by
  have z : ∀ w, 4 * count L (fun i => Corner T.rect (P i).rect x y ∧
        band T (P i) w (x==y)) ≤ depth (boxes T.slot w (x==y)) * T.size := by
    intro w
    exact unionBound h (boxesOK _ _ _) (Endpoint true T.rect x) (Endpoint false T.rect y)
      (fun i hi => inBoxes (a i hi) hw)
  unfold cornerAt
  rw [total_add,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (z true) (z false)

def cc (i : Int) := depth (allSmall i ++ near i) + depth (small i ++ near i) +
  depth (allSmall i) + depth (small i)

theorem cornerRow (a : ∀ i ∈ L, Aligned T (P i) (lab i)) (hw : 0 < T.size)
    (h : SingleCell L P lab T.size) :
    4 * total L (fun i => cornerPart T (P i)) ≤ 2 * cc T.slot * T.size := by
  have sum := total_mono (L := L) (fun i _ => cornerLocal T (P i))
  rw [total_add,total_add,total_add] at sum
  have ff := cornerAtBound a hw h false false
  have tt := cornerAtBound a hw h true true
  have ft := cornerAtBound a hw h false true
  have tf := cornerAtBound a hw h true false
  simp only [boxes,Bool.true_eq_false,beq_self_eq_true,Bool.false_eq_true,if_true,if_false,
    show (false == true) = false from rfl, show (true == false) = false from rfl,
    List.append_nil,Nat.add_mul] at ff tt ft tf
  unfold cc
  rw [Nat.mul_assoc]
  simp only [Nat.add_mul]
  omega

end
end ColoringRectangles.Corners

namespace ColoringRectangles.Corners
open Geometry Totals Charge
open Classical
noncomputable section
variable {T S : Placed}
variable {α : Type} {L : List α} {P : α → Placed} {lab : α → Int}

def markAt (T S : Placed) (e : Bool) :=
  ind (Mark T.rect S.rect T.mark e ∧ firstMark T S) +
  ind (Mark T.rect S.rect T.mark e ∧ 16*S.size ≤ T.size)

theorem markLocal (T S : Placed) :
    markPart T S ≤ markAt T S false + markAt T S true := by
  unfold markPart
  split
  · rename_i h
    have g : firstMark T S := h.2
    split
    · rename_i hf
      simp [markAt,g,hf,ind,bit]
      omega
    · rename_i hf
      simp [markAt,g,hf,ind,bit]
  · exact Nat.zero_le _

theorem markAtBound (a : ∀ i ∈ L, Aligned T (P i) (lab i)) (hw : 0 < T.size)
    (h : SingleCell L P lab T.size) (e : Bool) :
    4 * total L (fun i => markAt T (P i) e) ≤
      (depth (small T.slot ++ [plus T.slot]) + 80) * T.size := by
  have b₁ : 4 * count L (fun i => Mark T.rect (P i).rect T.mark e ∧ firstMark T (P i)) ≤
      depth (small T.slot ++ [plus T.slot]) * T.size :=
    unionBound h (markOK T.slot) (Endpoint true T.rect e) T.mark
      (fun i hi => firstMarkBoxes (a i hi) hw)
  have b₂ : count L (fun i => Mark T.rect (P i).rect T.mark e ∧
      16*(P i).size ≤ T.size) ≤ 20 * T.size := farPoint a hw h _ _
  unfold markAt
  rw [total_add,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add b₁ (show 4 * count L (fun i => Mark T.rect (P i).rect T.mark e ∧
    16*(P i).size ≤ T.size) ≤ 80 * T.size by omega)

def mc (i : Int) (d : Bool) := if d then depth (small i ++ [plus i]) + 80 else 0

theorem markRow (a : ∀ i ∈ L, Aligned T (P i) (lab i)) (hw : 0 < T.size)
    (h : SingleCell L P lab T.size) :
    4 * total L (fun i => markPart T (P i)) ≤ 2 * mc T.slot T.sign * T.size := by
  cases hb : T.base
  · simp [markPart,hb,total_const]
  · have sum := total_mono (L := L) (fun i _ => markLocal T (P i))
    rw [total_add] at sum
    have ml := markAtBound a hw h false
    have mr := markAtBound a hw h true
    rw [mc,if_pos (T.positiveBase hb),Nat.mul_assoc]
    omega

private theorem slotIndex (T : Placed) (q : Nat) (hq : T.cell = q) :
    T.cell + 2 * dir T.sign = T.slot := by
  unfold Placed.slot
  rw [hq]
  cases T.sign <;> rfl

/-- The exact corner and mark contribution in the normalized certificate.
Each unit of the geometric cost is one half of an edge, hence the 2. -/
theorem bound {L : List α} {P : α → Geometry.Placed} {T : Geometry.Placed}
    (h : Bounds L P T) (q : Nat) (hq : T.cell = q) :
    Totals.total L (fun i => Geometry.cornerPart T (P i) + Geometry.markPart T (P i)) *
      Charge.D ≤ 2 * Charge.cornerMark (T.cell + 2 * Charge.dir T.sign) T.sign * T.size := by
  obtain ⟨hw,lab,a,h⟩ := h
  have c := cornerRow a hw h
  have m := markRow a hw h
  rw [total_add,slotIndex T q hq]
  let n := total L (fun i => cornerPart T (P i)) + total L (fun i => markPart T (P i))
  let v := cc T.slot + mc T.slot T.sign
  have budget : 4 * n ≤ 2 * v * T.size := by
    unfold n v
    rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add c m
  change n * D ≤ 2 * (v * (D/4)) * T.size
  calc
    n * D = (4*n) * (D/4) := by rw [Nat.mul_comm 4 n,Nat.mul_assoc,denominators.2.2.2]
    _ ≤ 2 * v * T.size * (D/4) := Nat.mul_le_mul_right _ budget
    _ = 2 * (v * (D/4)) * T.size := by ac_rfl

end
end ColoringRectangles.Corners
