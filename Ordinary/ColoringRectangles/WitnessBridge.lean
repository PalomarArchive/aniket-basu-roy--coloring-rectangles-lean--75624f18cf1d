module

public import ColoringRectangles.Witness
public import ColoringRectangles.Recurrence

@[expose] public section

/-!
# Witness estimates feeding the geometric promotion recurrence

All counted lists here come by filtering and mapping the same indexed input.
The intermediate and supporting lists need not be disjoint by hypothesis.
No fiber, corner, witness, or size-eight count is an input to localFromFamily.
-/

namespace ColoringRectangles.WitnessBridge

open Layer Geometry Promotion Charge Window Totals
noncomputable section
variable {α : Type}

/-- The initial geometric data are common to all target and scale queries. -/
structure Family (α : Type) where
  L : List α
  R : α → Rect
  n : Nat
  lab : α → Nat
  ξ : α → Nat
  r : α → Nat
  z : α → Nat
  y : α → Nat
  depth : ∀ x v, count L (fun i => (R i).atPoint x v) ≤ 2^n
  labels : Witness.Labels L R lab ξ n
  init : Witness.Initial L R lab n r z y

theorem familyExists {L : List α} {R : α → Rect} {n : Nat}
    (dep : ∀ x v, count L (fun i => (R i).atPoint x v) ≤ 2^n) :
    ∃ F : Family α, F.L = L ∧ F.R = R ∧ F.n = n := by
  have hd : ∀ x v, Witness.tally (fun i => (R i).atPoint x v) L ≤ 2^n := by
    intro x v
    rw [Witness.tally_is_count]
    exact dep x v
  obtain ⟨lab,ξ,labels⟩ := Witness.labelsExist hd
  obtain ⟨r,z,y,init⟩ := Witness.initialExist L R lab n
  exact ⟨⟨L,R,n,lab,ξ,r,z,y,dep,labels,init⟩,rfl,rfl,rfl⟩

variable (F : Family α)

theorem Family.dep : ∀ x v, Witness.tally (fun i => (F.R i).atPoint x v) F.L ≤ 2^F.n := by
  intro x v
  rw [Witness.tally_is_count]
  exact F.depth x v

def projected (P : α → Prop) (S : α → Source) : List Source := (select F.L P).map S

def inter (P : α → Prop) : List Rect := (select F.L P).map F.R

def cell (i : α) (W : Nat) : Int := (F.lab i / W : Nat)

theorem nestedCell (i : α) (W : Nat) : cell F i (8*W) = cell F i W / 8 := by
  unfold cell
  rw [Nat.mul_comm 8, ← Nat.div_div_eq_div_mul]
  omega

theorem cellMono {W a b : Nat} (pos : 0 < W) (le : a ≤ b) : a/W ≤ b/W := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_div_le ..) le

theorem cellOrder {i T : α} {d : Bool} {W : Nat}
    (hi : i ∈ F.L) (ht : T ∈ F.L) (pos : 0 < W) (hc : Cross d (F.R i) (F.R T)) :
    if d then cell F i W ≤ cell F T W else cell F T W ≤ cell F i W := by
  cases d
  · have h : Witness.proper (F.R T) (F.R i) := ⟨hc.2,hc.1⟩
    have le := Witness.strict F.labels ht hi h
    have := cellMono pos (Nat.le_trans (Nat.le_of_lt le.1) le.2)
    simp only [Bool.false_eq_true,if_false,cell]
    exact_mod_cast this
  · have h : Witness.proper (F.R i) (F.R T) := hc
    have le := Witness.strict F.labels hi ht h
    have := cellMono pos (Nat.le_trans (Nat.le_of_lt le.1) le.2)
    simp only [if_true,cell]
    exact_mod_cast this

/-- A formal version of Lemma 10(b) accepting the actual signed slot
difference j from an aligned label cell. This includes impossible
negative source cells automatically, as they have no occurrences. -/
theorem baseCount {T : α} (ht : T ∈ F.L) {j W : Nat}
    (large : 1 < W) (hj : j ≤ 3)
    {P : α → Prop}
    (facts : ∀ i ∈ F.L, P i → Cross true (F.R i) (F.R T) ∧ F.r i = W ∧
      ¬(F.R T).Y (F.y i) ∧ cell F T W = cell F i W + j) :
    count F.L P ≤ 2*(j+1)*W := by
  by_cases hn : 0 < count F.L P
  · have pn := hn
    rw [← Witness.tally_is_count] at pn
    obtain ⟨i,hi,pi⟩ := Witness.tally_pos.mp pn
    have ii := facts i hi pi
    obtain ⟨k,hk,he⟩ := F.init.scale i hi
    have hkw : W = 2^k := ii.2.1.symm.trans he
    have eq : F.lab T/W = F.lab i/W+j := by
      have := ii.2.2.2
      unfold cell at this
      omega
    have u : F.lab T < (F.lab i/W+j+1)*W :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < W)).mp (by omega)
    rw [← Witness.tally_is_count, Nat.mul_assoc]
    apply Nat.le_of_lt
    apply Witness.initialOutside F.labels F.init ht hk hkw large u hj
    intro a ha pa
    obtain ⟨cross,rw',ym,ec⟩ := facts a ha pa
    have same : F.lab a/W = F.lab i/W := by
      unfold cell at ec
      omega
    have pos : 0 < W := by omega
    have lb := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq same.symm)
    have ub : F.lab a < (F.lab i/W+1)*W := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [Nat.succ_mul] at ub
    have cp : Witness.proper (F.R a) (F.R T) := cross
    exact ⟨⟨⟨lb,ub,cp.1⟩,cp.2⟩,rw',ym⟩
  · omega

/-- Each member is a promoted proper source in the cell at signed
distance j, hence the needed fiber inequalities follow from initial data. -/
theorem fibers {T : α} (ht : T ∈ F.L) {k j W : Nat} (hk : k ≤ F.n)
    (hw : W = 2^k) {P : α → Prop} {d : Bool}
    (hi : ∀ i ∈ F.L, P i → Cross d (F.R i) (F.R T) ∧ F.r i < W ∧
      cell F i W = cell F T W - dir d*j) :
    FiberCap (inter F P) d W j := by
  let c := (cell F T W - dir d*j).toNat
  by_cases ne : ∃ i ∈ F.L, P i
  · obtain ⟨i,hi',pi⟩ := ne
    have cells : ∀ a ∈ F.L, P a → F.lab a / W = c := by
      intro a ha pa
      have he := (hi a ha pa).2.2
      exact congrArg Int.toNat he
    have hu : d = true → F.lab T/W = c+j := by
      intro hd
      have he := (hi i hi' pi).2.2
      have cc := cells i hi' pi
      simp [hd,dir,cell] at he
      omega
    apply Witness.promotionCap F.labels F.init ht hk hw F.dep d hu
    intro a ha pa
    refine ⟨cells a ha pa,(hi a ha pa).2.1,?_⟩
    intro hd
    subst d
    exact (hi a ha pa).1
  · have nil : select F.L P = [] := by
      cases h : select F.L P with
      | nil => rfl
      | cons i t =>
        have hm : i ∈ select F.L P := by simp [h]
        exact False.elim (ne ⟨i,member.mp hm⟩)
    cases d <;> simp [FiberCap,inter,nil,count,total]


/-- Direct form for any filtered list of positive proper base hits. The
unit case needs equal labels, which is impossible for a proper crossing. -/
theorem baseHitsBound {β : Type} {T : α} (ht : T ∈ F.L) {W j : Nat}
    (caseSize : 1 < W ∨ (W = 1 ∧ j = 0)) (hj : j ≤ 3)
    (Q : α → Prop) (S : α → β) (p : β → Prop)
    (facts : ∀ i ∈ F.L, Q i → p (S i) → Cross true (F.R i) (F.R T) ∧ F.r i = W ∧
      ¬(F.R T).Y (F.y i) ∧ cell F T W = cell F i W + j) :
    count ((select F.L Q).map S) p ≤ 2*(j+1)*W := by
  rw [Witness.count_projection,Witness.tally_is_count]
  rcases caseSize with big | ⟨hw,hj'⟩
  · exact baseCount F ht big hj (P:=fun i => Q i ∧ p (S i)) (fun i hi h => facts i hi h.1 h.2)
  · subst W j
    by_cases hp : 0 < count F.L (fun i => Q i ∧ p (S i))
    · rw [← Witness.tally_is_count] at hp
      obtain ⟨i,hi,qi,pi⟩ := Witness.tally_pos.mp hp
      obtain ⟨cr,_,_,eq⟩ := facts i hi qi pi
      have := Witness.strict F.labels hi ht cr
      simp [cell] at eq
      omega
    · omega

/-- Facts read off a scale-W query. The source slot is measured on the
source's own grid. The large-class sources require no index equation
because only failed tests are used for those sources. -/
structure Sources (T : α) (d : Bool) (W : Nat) (Q : α → Prop) (S : α → Source) : Prop where
  valid : ∀ i ∈ F.L, Q i → (S i).valid d (F.R T)
  geom : ∀ i ∈ F.L, Q i → (S i).rect = F.R i
  four : ∀ i ∈ F.L, Q i → (S i).size = .four →
    F.r i < 4*W ∧ cell F i (4*W) = (S i).slot - 2*dir (S i).sign
  eight : ∀ i ∈ F.L, Q i → (S i).size = .eight →
    cell F i (8*W) = (S i).slot - 2*dir (S i).sign ∧
    ((S i).base = true → F.r i = 8*W ∧ (S i).mark = F.y i) ∧
    ((S i).base = false → F.r i < 8*W)

variable {F} {T : α} {Q : α → Prop} {S : α → Source}
  {d b : Bool} {W j h : Nat} {t : Int}

theorem Sources.allValid (src : Sources F T d W Q S) :
    ∀ s ∈ projected F Q S, s.valid d (F.R T) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hi,qi⟩ := member.mp hi
  exact src.valid i hi qi

theorem fourWidth (hw : W=2^h) : 4*W = 2^(h+2) := by
  rw [Nat.pow_add, hw, Nat.mul_comm]
theorem eightWidth (hw : W=2^h) : 8*W = 2^(h+3) := by
  rw [Nat.pow_add, hw, Nat.mul_comm]
theorem sixteenWidth (hw : W=2^h) : 16*W = 2^(h+4) := by
  rw [Nat.pow_add, hw, Nat.mul_comm]

theorem fourDiagonal (src : Sources F T d W Q S) (hw : W=2^h) (k : Int) (e : Bool) :
    count (projected F Q S) (diagonal (F.R T) .four (slice k) e) ≤ 16*(4*W) := by
  unfold projected
  rw [Witness.count_projection]
  apply Nat.le_of_lt
  apply Witness.initialDepth F.init F.dep
    (x:=Endpoint true (F.R T) e) (v:=Endpoint false (F.R T) e)
    (c:=(k-2*dir d).toNat) (fourWidth hw)
  rintro i hi ⟨qi,h4,hk,pt⟩
  obtain ⟨ri,gi⟩ := src.four i hi qi h4
  have sign := ((src.valid i hi qi).2.2.1 h4).2
  unfold slice at hk
  rw [sign,hk] at gi
  rw [src.geom i hi qi] at pt
  exact ⟨congrArg Int.toNat gi,pt,ri⟩

theorem negativeDiagonal (src : Sources F T d W Q S) (hw : W=2^h) (k : Int) (e : Bool) :
    count (projected F Q S) (negCorner (F.R T) k e) ≤ 16*(8*W) := by
  unfold projected
  rw [Witness.count_projection]
  apply Nat.le_of_lt
  apply Witness.initialDepth F.init F.dep
    (x:=Endpoint true (F.R T) e) (v:=Endpoint false (F.R T) e)
    (c:=(k-2*dir false).toNat) (eightWidth hw)
  rintro i hi ⟨qi,⟨h8,hk,pt⟩,hs⟩
  obtain ⟨gi,_,prom⟩ := src.eight i hi qi h8
  have notBase : (S i).base = false := by
    have hb := (src.valid i hi qi).2.1
    cases he : (S i).base with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hs.symm.trans (hb he)))
  unfold slice at hk
  rw [hs,hk] at gi
  rw [src.geom i hi qi] at pt
  exact ⟨congrArg Int.toNat gi,pt,prom notBase⟩

theorem eightOrder (src : Sources F T d W Q S) (ht : T ∈ F.L) (hw : W=2^h)
    (ct : cell F T W = t) (E : List Int) (s : Source)
    (hs : s ∈ projected F Q S) (hit : properHit (F.R T) d .eight (group E) s) :
    if d then s.slot - 2*dir s.sign ≤ t/8 else t/8 ≤ s.slot - 2*dir s.sign := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hi,qi⟩ := member.mp hi
  have cp := hit.2.2.1
  rw [src.geom i hi qi] at cp
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  have ord := cellOrder F hi ht (W:=8*W) (by omega) cp
  rw [(src.eight i hi qi hit.1).1,nestedCell,ct] at ord
  exact ord

theorem eightOutside (src : Sources F T d W Q S) (ht : T ∈ F.L) (hw : W=2^h)
    (ct : cell F T W = t) (k : Int) (near : t/8 - 1 ≤ k ∧ k ≤ t/8 + 1) :
    count (projected F Q S) (baseHits (F.R T) k) ≤ 2*(3+t/8-k).toNat*(8*W) := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  have eq : (3+t/8-k).toNat = (2+t/8-k).toNat+1 := by omega
  rw [eq]
  apply baseHitsBound F ht (Or.inl (by omega)) (by omega) Q S
  rintro i hi qi ⟨⟨h8,hk,cp,no⟩,base⟩
  obtain ⟨gi,hbase,_⟩ := src.eight i hi qi h8
  obtain ⟨ri,mark⟩ := hbase base
  have hs := (src.valid i hi qi).2.1 base
  unfold slice at hk
  rw [hk,hs] at gi
  rw [src.geom i hi qi] at cp
  refine ⟨cp,ri,?_,?_⟩
  · intro yi
    apply no
    rw [mark]
    exact ⟨rfl,base,yi⟩
  · rw [nestedCell,ct]
    simp [dir] at gi
    omega


/-- The positive diagonal bound uses the union of pairs of adjacent
8W-label cells. In particular, two slot offsets giving the same parent
cell are only counted once. -/
def parents (E : List Int) : List Cell :=
  ((E.map (fun k => (k-2,(1:Nat)))).map toCell).eraseDups

theorem parentMem (E : List Int) (c : Cell) :
    c ∈ parents E ↔ ∃ k ∈ E, (2,(k-2)/2) = c := by
  unfold parents
  rw [memDedup,List.map_map,List.mem_map]
  rfl

theorem parentLen (E : List Int) (c : Cell) (hc : c ∈ parents E) : c.1 = 2 := by
  obtain ⟨_,_,rfl⟩ := (parentMem E c).mp hc
  rfl

theorem plusCells_eq (E : List Int) :
    plusCells E = 16 * total (parents E) (fun _ => 2) := by
  let es := parents E
  change 16 * (es.map (fun c => if es.any (strictlyInside c) then 0 else c.1)).sum = _
  apply congrArg (Nat.mul 16)
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hfalse : es.any (strictlyInside c) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨h,hh,hit⟩ := List.any_eq_true.mp hit
    simp [strictlyInside,parentLen E c hc,parentLen E h hh] at hit
  rw [hfalse]
  simpa only [Bool.false_eq_true,if_false] using parentLen E c hc

theorem positiveDiagonal (src : Sources F T d W Q S) (hw : W=2^h)
    (E : List Int) (e : Bool) :
    count (projected F Q S)
      (fun s => diagonal (F.R T) .eight (group E) e s ∧ s.sign = true)
      ≤ plusCells E * (8*W) := by
  unfold projected
  rw [Witness.count_projection,Witness.tally_is_count]
  let P : Cell → α → Prop := fun c i =>
    F.lab i/(16*W) = c.2.toNat ∧
    (F.R i).atPoint (Endpoint true (F.R T) e) (Endpoint false (F.R T) e) ∧
    F.r i < 16*W
  have cap : ∀ c ∈ parents E, count F.L (P c) ≤ 16*(16*W) := by
    intro c _
    rw [← Witness.tally_is_count]
    exact Nat.le_of_lt (Witness.initialDepth F.init F.dep
      (c:=c.2.toNat) (x:=Endpoint true (F.R T) e) (v:=Endpoint false (F.R T) e)
      (sixteenWidth hw) (p:=P c) (fun _ _ h => h))
  refine Nat.le_trans (cover (ks:=parents E) P ?_) ?_
  · rintro i hi ⟨qi,⟨h8,hk,pt⟩,sgn⟩
    obtain ⟨gi,base,prom⟩ := src.eight i hi qi h8
    have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
    refine ⟨(2,((S i).slot-2)/2),(parentMem _ _).mpr ⟨(S i).slot,hk,rfl⟩,?_⟩
    rw [src.geom i hi qi] at pt
    refine ⟨?_,pt,?_⟩
    · change F.lab i/(16*W) = (((S i).slot-2)/2).toNat
      rw [show 16*W = (8*W)*2 by omega, ← Nat.div_div_eq_div_mul]
      rw [sgn, show dir true = 1 by rfl, Int.mul_one] at gi
      rw [← gi]
      rfl
    · cases he : (S i).base
      · have := prom he
        omega
      · have := (base he).1
        omega
  · apply Nat.le_trans (total_mono (g:=fun _ => 16*(16*W)) cap)
    rw [plusCells_eq,total_const,total_const]
    exact Nat.le_of_eq (by
      rw [show 16*W = 2*(8*W) by omega]
      ac_rfl)

theorem eightDepth (src : Sources F T d W Q S) (ht : T ∈ F.L) (hw : W=2^h)
    (ct : cell F T W = t) (hj : j ≤ 4) (b : Bool) :
    EightDepth (F.R T) t d W (projected F Q S) (remaining t d j 8 b) where
  order := eightOrder src ht hw ct _
  positive := positiveDiagonal src hw _
  negative := fun _ k _ => negativeDiagonal src hw k
  outside := fun _ k mk => eightOutside src ht hw ct k (eightOffset hj mk)


/-- Construct the Local record from the indexed family's crossing, size
and cell data, plus the three actual test inequalities. None of the
input hypotheses assert a fiber bound, a witness count, a corner depth,
or an estimate on the number of promoted rectangles. -/
theorem localFromFamily (src : Sources F T d W Q S) (ht : T ∈ F.L)
    (hk : h ≤ F.n) (hw : W = 2^h) (ct : cell F T W = t) (hj : j ≤ 4)
    {P : α → Prop}
    (intermediate : ∀ i ∈ F.L, P i → Cross d (F.R i) (F.R T) ∧ F.r i < W ∧
      cell F i W = cell F T W - dir d*j)
    (trigger : ∀ i ∈ F.L, P i → theta d*W ≤
      count (tokens (projected F Q S)) (test (F.R i) t d j))
    (survived : b = true → count (tokens (projected F Q S)) (test (F.R T) t d 0)
      ≤ theta d*W)
    (earlier : count (tokens (projected F Q S)) (coarse (F.R T) t d) ≤ 2*(theta d*W)) :
    Local (F.R T) t d W j b (inter F P) (projected F Q S) where
  scale := by rw [hw]; exact Nat.pow_pos (by decide)
  offset := hj
  valid := src.allValid
  cross := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hi,pi⟩ := member.mp hi
    exact (intermediate i hi pi).1
  fibers := fibers F ht hk hw intermediate
  trigger := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hi,pi⟩ := member.mp hi
    exact trigger i hi pi
  survived := survived
  earlier := earlier
  four := fun k _ => fourDiagonal src hw k
  eight := eightDepth src ht hw ct hj b


/-! ## From actual failed and successful tests to a recurrence tree -/

def childP (F : Family α) (T : α) (d : Bool) (Q : α → Prop) (S : α → Source)
    (k : Int) (i : α) := Q i ∧ properHit (F.R T) d .four (slice k) (S i)

theorem projectFilter {β γ : Type} {F : α → β} {G : β → γ} {R : α → γ}
    {L : List α} {p : α → Prop} {q : β → Prop}
    (eqn : ∀ i ∈ L, p i → G (F i) = R i) :
    (select ((select L p).map F) q).map G =
      (select L (fun i => p i ∧ q (F i))).map R := by
  classical
  induction L with
  | nil => rfl
  | cons i L ih =>
    have tail := ih (fun j hj => eqn j (List.mem_cons_of_mem i hj))
    by_cases pi : p i
    · have e := eqn i (List.mem_cons_self ..) pi
      by_cases qi : q (F i) <;>
        simp [select,List.filter_cons,pi,qi,e] at tail ⊢ <;> exact tail
    · simp [select,List.filter_cons,pi] at tail ⊢
      exact tail

theorem children_eq (src : Sources F T d W Q S) (k : Int) :
    children (F.R T) d (projected F Q S) k = inter F (childP F T d Q S k) :=
  projectFilter (q:=properHit (F.R T) d .four (slice k)) (G:=Source.rect)
    (F:=S) (p:=Q) (R:=F.R) src.geom

theorem nextCell (F : Family α) (T : α) (W : Nat) :
    cell F T (4*W) = cell F T W / 4 := by
  unfold cell
  rw [Nat.mul_comm 4, ← Nat.div_div_eq_div_mul]
  omega

theorem childGeometry (src : Sources F T d W Q S) (ct : cell F T W = t)
    (hj : j ≤ 4) {k : Int} (hk : k ∈ remaining t d j 4 b)
    {i : α} (hi : i ∈ F.L) (pi : childP F T d Q S k i) :
    Cross d (F.R i) (F.R T) ∧ F.r i < 4*W ∧
      cell F i (4*W) = cell F T (4*W) - dir d * off t d k := by
  obtain ⟨qi,h4,sl,cr,_⟩ := pi
  obtain ⟨ri,idx⟩ := src.four i hi qi h4
  have sign := ((src.valid i hi qi).2.2.1 h4).2
  rw [src.geom i hi qi] at cr
  unfold slice at sl
  refine ⟨cr,ri,?_⟩
  rw [idx,sign,sl,nextCell,ct]
  have range := fourOffset hj hk
  cases d <;> simp [dir,off] at range ⊢ <;> omega

/-- Data recorded at each dyadic scale of a single direction.
P h lists promoted members of that sign, and (Q h,S h) produces
the potential supporting sources for the window tests.
The triggering inequalities refer to the actual test function,
with no bound on the number of promoted members. -/
structure Tests (F : Family α) (T : α) (d : Bool) (h₀ : Nat) (b₀ : Bool)
    (P Q : Nat → α → Prop) (S : Nat → α → Source) : Prop where
  scale : ∀ h ≥ h₀, ∀ i ∈ F.L, P h i → h ≤ F.n
  sources : ∀ h ≥ h₀, h ≤ F.n → Sources F T d (2^h) (Q h) (S h)
  inherit : ∀ h ≥ h₀, h ≤ F.n → ∀ i ∈ F.L, Q h i → (S h i).size = .four → P (h+2) i
  trigger : ∀ h ≥ h₀, h ≤ F.n → ∀ j : Nat, j ≤ 4 → ∀ i ∈ F.L, P h i →
    cell F i (2^h) = cell F T (2^h) - dir d*j →
    theta d * 2^h ≤ count (tokens (projected F (Q h) (S h)))
      (test (F.R i) (cell F T (2^h)) d j)
  survived : ∀ h ≥ h₀, h ≤ F.n → (h₀ < h ∨ b₀ = true) →
    count (tokens (projected F (Q h) (S h))) (test (F.R T) (cell F T (2^h)) d 0)
      ≤ theta d*2^h
  earlier : ∀ h ≥ h₀, h ≤ F.n →
    count (tokens (projected F (Q h) (S h))) (coarse (F.R T) (cell F T (2^h)) d)
      ≤ 2*(theta d*2^h)


variable {h₀ : Nat} {b₀ : Bool}
  {promoters supporters : Nat → α → Prop} {records : Nat → α → Source}

theorem buildTree
    (tests : Tests F T d h₀ b₀ promoters supporters records) (ht : T ∈ F.L)
    (fuel : Nat) {h j : Nat} {b : Bool} {P : α → Prop}
    (large : F.n < h+fuel) (h₁ : h₀ ≤ h) (hj : j ≤ 4)
    (keep : b = true → h₀ < h ∨ b₀ = true)
    (picked : ∀ i ∈ F.L, P i → promoters h i ∧
      Cross d (F.R i) (F.R T) ∧ F.r i < 2^h ∧
      cell F i (2^h) = cell F T (2^h) - dir d*j) :
    Tree (F.R T) d (cell F T (2^h)) (2^h) j b (inter F P) := by
  induction fuel generalizing h j b P with
  | zero =>
    have nil : select F.L P = [] := by
      cases eqn : select F.L P with
      | nil => rfl
      | cons i _ =>
        obtain ⟨hi,pi⟩ := member.mp (show i ∈ select F.L P by simp [eqn])
        have hk := tests.scale h h₁ i hi (picked i hi pi).1
        omega
    rw [inter,nil,List.map_nil]
    exact .empty
  | succ fuel ih =>
    by_cases ok : h ≤ F.n
    · have src := tests.sources h h₁ ok
      have loc := localFromFamily src ht ok (hw:=rfl) rfl hj
        (P:=P) (fun i hi pi => (picked i hi pi).2)
        (fun i hi pi => tests.trigger h h₁ ok j hj i hi (picked i hi pi).1
          (picked i hi pi).2.2.2)
        (b:=b) (fun keep' => tests.survived h h₁ ok (keep keep')) (tests.earlier h h₁ ok)
      refine Tree.node loc ?_
      intro k hk
      have idx := (fourOffset hj hk).2
      rw [children_eq src,← nextCell, fourWidth (h:=h) rfl]
      apply ih (by omega) (by omega) idx (fun _ => Or.inl (by omega))
      intro i hi pi
      refine ⟨tests.inherit h h₁ ok i hi pi.1 pi.2.1,?_⟩
      have geom := childGeometry src rfl hj hk hi pi
      rw [fourWidth (h:=h) rfl] at geom
      exact geom
    · exact ih (by omega) h₁ hj keep picked

theorem treeFromTests
    (tests : Tests F T d h b promoters supporters records) (ht : T ∈ F.L)
    (hj : j ≤ 4) {P : α → Prop}
    (picked : ∀ i ∈ F.L, P i → promoters h i ∧
      Cross d (F.R i) (F.R T) ∧ F.r i < 2^h ∧
      cell F i (2^h) = cell F T (2^h) - dir d*j) :
    Tree (F.R T) d (cell F T (2^h)) (2^h) j b (inter F P) :=
  buildTree tests ht (F.n+1) (by omega) (Nat.le_refl _) hj (fun hb => Or.inr hb) picked

end
end ColoringRectangles.WitnessBridge

