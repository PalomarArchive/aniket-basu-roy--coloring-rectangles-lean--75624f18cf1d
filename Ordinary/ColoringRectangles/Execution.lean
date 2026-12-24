module

public import ColoringRectangles.Alignment
public import ColoringRectangles.Schedule

@[expose] public section

/-!
# From simultaneous decisions to the geometric charge hypotheses

The primitive tests are on the final placement function. A source can be
seen at scale W only if already assigned strictly above W. The two endpoint
indicators each count the source at most once, irrespective of the number
of successful offsets in its window.
-/
namespace ColoringRectangles.Execution
open Geometry WitnessBridge Totals Charge Window Promotion
open Classical
noncomputable section
variable {α : Type}

def hit (F : Family α) (t : α) (d : Bool) (W : Nat) (s : Placed) (e : Bool) :=
  Retained d s.rect (F.R t) s.base s.mark e ∧
  ∃ r : Nat, s.size = r*W ∧ (8 ≤ r ∨ (4 ≤ r ∧ s.base = false ∧ s.sign = d)) ∧
    s.slot ∈ bins (cell F t W) d 0 r

def load (F : Family α) (P : α → Placed) (t : α) (d : Bool) (W : Nat) : Nat :=
  total F.L (fun i => ind (hit F t d W (P i) false) + ind (hit F t d W (P i) true))

/-- Only the test for the winning sign and the tests at scales actually
survived are needed. The argument works with either way of breaking ties. -/
structure Decisions (F : Family α) (P : α → Placed) : Prop where
  promote : ∀ t ∈ F.L, (P t).base = false →
    theta (P t).sign * (P t).size ≤ load F P t (P t).sign (P t).size
  survive : ∀ t ∈ F.L, ∀ d, ∀ h ≤ F.n, (P t).size < 2^h →
    load F P t d (2^h) < theta d * 2^h

variable {F : Family α} {P : α → Placed} {t i : α}
  {s : Placed} {h j W r : Nat} {d e : Bool}

def matching (s : Placed) (d : Bool) := s.base = false ∧ s.sign = d

/-- Exact interpretation of a slot-index test as inclusion of a whole
width-W cell. Slot indices may be negative, so division is Euclidean. -/
theorem slotIff {q : Int} (pr : 0 < r) (pw : 0 < W) (eq : s.size = r*W) :
    s.slot = q / (r : Int) ↔
      s.start ≤ q*W ∧ q*W+W ≤ s.start+s.size := by
  have rpos : (0:Int) < r := by omega
  have wpos : (0:Int) < W := by omega
  have mul (x y : Int) : x*W ≤ y*W ↔ x ≤ y :=
    ⟨fun le => Int.le_of_mul_le_mul_right le wpos,
      fun le => Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt wpos)⟩
  have hi : s.start+s.size = ((s.slot+1)*r)*W := by
    rw [Placed.start,eq,Int.natCast_mul,Int.add_mul,Int.one_mul,Int.add_mul,Int.mul_assoc]
  rw [hi, Placed.start,eq,Int.natCast_mul,← Int.mul_assoc,
    show q*W+W = (q+1)*W by rw [Int.add_mul,Int.one_mul],mul,mul,
    ← Int.le_ediv_iff_mul_le rpos]
  have upper := Int.ediv_lt_iff_lt_mul (a:=q) (b:=s.slot+1) rpos
  omega

/-- The primitive test is equivalent to the geometric rule stated with
width thresholds and inclusion of one of six translated label cells. -/
theorem hitIff (a : Row.Dyadic s) (hw : W = 2^h) :
    hit F t d W s e ↔
      Retained d s.rect (F.R t) s.base s.mark e ∧
      (8*W ≤ s.size ∨ (4*W ≤ s.size ∧ matching s d)) ∧
      ∃ j : Int, -1 ≤ j ∧ j ≤ 4 ∧
        s.start ≤ (cell F t W - dir d*j)*W ∧
        (cell F t W - dir d*j)*W+W ≤ s.start+s.size := by
  have pw : 0 < W := hw.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  constructor
  · rintro ⟨live',r,eq,thr,mem⟩
    obtain ⟨j,lo,hi,idx⟩ := inBins.mp mem
    simp only [Int.natCast_zero,Int.zero_add] at idx
    refine ⟨live',?_,j,lo,hi,(slotIff (by omega) pw eq).mp idx⟩
    rw [eq]
    rcases thr with hr|⟨hr,m⟩
    · exact .inl (Nat.mul_le_mul_right _ hr)
    · exact .inr ⟨Nat.mul_le_mul_right _ hr,m⟩
  · rintro ⟨live',thr,j,lo,hi,inc⟩
    obtain ⟨k,hk⟩ := a
    have le : W ≤ s.size := by omega
    rw [hw,hk] at le
    have idx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    have eq : s.size = 2^(k-h)*W := by rw [hw,hk,← Nat.pow_add,Nat.sub_add_cancel idx]
    refine ⟨live',2^(k-h),eq,?_,inBins.mpr ⟨j,lo,hi,?_⟩⟩
    · rw [eq] at thr
      rcases thr with hr|⟨hr,m⟩
      · exact .inl (Nat.le_of_mul_le_mul_right hr pw)
      · exact .inr ⟨Nat.le_of_mul_le_mul_right hr pw,m⟩
    · simp only [Int.natCast_zero,Int.zero_add]
      exact (slotIff (Nat.pow_pos (by decide)) pw eq).mpr inc

/-- The classes in the geometric recurrence are disjoint on the assigned
dyadic scales. In particular an 8W matching source belongs to the
coarser failed test. -/
structure ClassOf (s : Placed) (d : Bool) (W : Nat) (z : Size) : Prop where
  ratio : s.size = z.ratio * W
  four : z = .four → matching s d
  eight : z = .eight → ¬ matching s d
  larger : z = .large 0 → matching s d

def allowed (d : Bool) (W : Nat) (s : Placed) := ∃ z, ClassOf s d W z

def classify (d : Bool) (W : Nat) (s : Placed) : Size :=
  if a : allowed d W s then Classical.choose a else .four

def record (d : Bool) (W : Nat) (s : Placed) : Source :=
  ⟨s.rect, s.base, s.mark, classify d W s, s.slot, s.sign⟩

theorem classified (a : allowed d W s) : ClassOf s d W (record d W s).size := by
  change ClassOf s d W (classify d W s)
  rw [classify, dif_pos a]
  exact Classical.choose_spec a

theorem allows (a : Row.Dyadic s) (eq : s.size = r * 2^h)
    (threshold : 8 ≤ r ∨ (4 ≤ r ∧ matching s d)) : allowed d (2^h) s := by
  obtain ⟨k,hk⟩ := a
  have r4 : 4 ≤ r := by omega
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  have hk' : h+2 ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk, eq, ← fourWidth (h:=h) rfl]
    exact Nat.mul_le_mul_right _ r4
  by_cases small : k = h+2
  · subst k
    rw [← fourWidth (h:=h) rfl] at hk
    have er := Nat.eq_of_mul_eq_mul_right pos (eq.symm.trans hk)
    exact ⟨.four,hk,fun _ => (threshold.resolve_left (by omega)).2,
      by simp,by simp⟩
  by_cases mid : k = h+3
  · subst k
    rw [← eightWidth (h:=h) rfl] at hk
    by_cases m : matching s d
    · exact ⟨.large 0,hk,by simp,by simp,fun _ => m⟩
    · exact ⟨.eight,hk,by simp,fun _ => m,by simp⟩
  have large : h+4 ≤ k := by omega
  let v := 2^(k-(h+3))
  have v2 : 2 ≤ v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k-(h+3))
  refine ⟨.large (v-1), ?_, by simp, by simp, ?_⟩
  · change s.size = 8*(v-1+1)*2^h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.mul_comm 8, Nat.mul_assoc,
      eightWidth (h:=h) rfl, hk, ← Nat.pow_add, Nat.sub_add_cancel (by omega : h+3 ≤ k)]
  · intro eq'
    have := Size.large.inj eq'
    omega

theorem threshold {z : Size} (a : ClassOf s d W z) :
    8 ≤ z.ratio ∨ (4 ≤ z.ratio ∧ s.base = false ∧ s.sign = d) := by
  cases z with
  | four => exact .inr ⟨by decide,a.four rfl⟩
  | eight => exact .inl (by decide)
  | large n => exact .inl (by simp [Size.ratio]; omega)

theorem above (a : allowed d W s) : 4*W ≤ s.size := by
  obtain ⟨z,c⟩ := a
  have := threshold c
  rw [c.ratio]
  exact Nat.mul_le_mul_right _ (by omega)


theorem promotedStrict (a : Alignment F P) (hi : i ∈ F.L) (b : (P i).base = false) :
    F.r i < (P i).size := by
  have x := a.init i hi
  have y : F.r i ≠ (P i).size := fun h => by
    have := (a.base i hi).mpr h
    simp [b] at this
  omega

theorem indexOf (a : Alignment F P) (hi : i ∈ F.L) (eq : (P i).size = W) :
    cell F i W = (P i).slot - 2 * dir (P i).sign := by
  rw [← eq, ← a.cell i hi]
  cases hd : (P i).sign <;> simp [Placed.slot,hd,dir] <;> omega

def supporters (P : α → Placed) (d : Bool) (h : Nat) (i : α) := allowed d (2^h) (P i)

def records (P : α → Placed) (d : Bool) (h : Nat) (i : α) := record d (2^h) (P i)

theorem sources (a : Alignment F P)
    (rank : ∀ i ∈ F.L, i ≠ t → RankedPair (F.R i) (F.R t))
    (wait : (P t).size ≤ 2^h) :
    Sources F t d (2^h) (supporters P d h) (records P d h) := by
  constructor
  · intro i hi ok
    have big := above ok
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have ne : i ≠ t := by intro he; subst i; omega
    have c := classified ok
    refine ⟨?_, (P i).positiveBase, c.four, c.eight, c.larger⟩
    change RankedPair (P i).rect (F.R t)
    rw [a.rect i hi]
    exact rank i hi ne
  · exact fun i hi _ => a.rect i hi
  · intro i hi ok four
    have c := classified ok
    have eq : (P i).size = 4*2^h := by
      have he := c.ratio
      change (P i).size = (records P d h i).size.ratio * 2^h at he
      rw [four] at he
      exact he
    exact ⟨eq ▸ promotedStrict a hi (c.four four).1, indexOf a hi eq⟩
  · intro i hi ok eight
    have c := classified ok
    have eq : (P i).size = 8*2^h := by
      have he := c.ratio
      change (P i).size = (records P d h i).size.ratio * 2^h at he
      rw [eight] at he
      exact he
    refine ⟨indexOf a hi eq, fun b => ⟨((a.base i hi).mp b).trans eq,a.mark i hi⟩, ?_⟩
    exact fun b => eq ▸ promotedStrict a hi b

theorem inheritFour (ok : supporters P d h i) (four : (records P d h i).size = .four) :
    promotedAt P d (h+2) i := by
  have c := classified ok
  refine ⟨?_,c.four four⟩
  have he : (P i).size = (records P d h i).size.ratio * 2^h := c.ratio
  rw [four] at he
  rw [← fourWidth (h:=h) rfl]
  exact he

theorem tokenSum (L : List α) (Q : α → Prop) (S : α → Source) (p : Token → Prop) :
    count (tokens ((select L Q).map S)) p =
    total L (fun i => ind (Q i ∧ p (S i,false)) + ind (Q i ∧ p (S i,true))) := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [cons,←ih]
    by_cases q : Q i <;>
      simp [tokens,select,List.filter_cons,q,count,ind,Nat.add_assoc]


theorem shifted {k t : Int} :
    k ∈ bins t d j r ↔ k ∈ bins (t - dir d * (j:Int)) d 0 r := by
  simp only [inBins,Int.natCast_zero,Int.zero_add,Int.mul_add,Int.sub_sub]

/-- Window membership in the original algorithm agrees exactly with
the support test on a promoted rectangle j cells away. -/
theorem direct {u : Int} (a : Row.Dyadic s)
    (eq : cell F t (2^h) = u - dir d*j) :
    (allowed d (2^h) s ∧ test (F.R t) u d j (record d (2^h) s,e)) ↔
      hit F t d (2^h) s e := by
  constructor
  · rintro ⟨ok,live',bin⟩
    have c := classified ok
    refine ⟨live',(record d (2^h) s).size.ratio,c.ratio,threshold c,?_⟩
    rw [eq]
    exact shifted.mp bin
  · rintro ⟨live',r,he,hr,bin⟩
    have ok := allows (d:=d) a he hr
    have c := classified ok
    have ratio := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<2))
      (he.symm.trans c.ratio)
    refine ⟨ok,live',?_⟩
    rw [eq,ratio] at bin
    exact shifted.mpr bin

theorem onTest (a : Alignment F P) {u : Int} (eq : cell F t (2^h) = u - dir d*j) :
    count (tokens (projected F (supporters P d h) (records P d h)))
      (test (F.R t) u d j) = load F P t d (2^h) := by
  rw [projected,tokenSum,load,total,total]
  congr 1
  apply List.map_congr_left
  intro i hi
  have cmp (e : Bool) := propext (direct (e:=e) (a.dyadic hi) eq)
  unfold supporters records
  rw [cmp false,cmp true]

theorem twice (F : Family α) (t : α) (W : Nat) : cell F t (2*W) = cell F t W / 2 := by
  unfold cell
  rw [Nat.mul_comm 2, ← Nat.div_div_eq_div_mul]
  omega

theorem parentHit
    (q : allowed d W s ∧ coarse (F.R t) (cell F t W) d (record d W s,e)) :
    hit F t d (2*W) s e := by
  obtain ⟨ok,live',n,large,bin⟩ := q
  change (record d W s).size = .large n at large
  have c := classified ok
  refine ⟨live',4*(n+1),?_,?_,?_⟩
  · have he := c.ratio
    rw [large] at he
    change s.size = 8*(n+1)*W at he
    rw [he,show 8 = 4*2 by decide]
    ac_rfl
  · cases n with
    | zero => exact .inr ⟨by decide,c.larger large⟩
    | succ n => exact .inl (by omega)
  · rw [twice]
    exact bin

theorem coarseLe (F : Family α) (P : α → Placed) (t : α) (d : Bool) (h : Nat) :
    count (tokens (projected F (supporters P d h) (records P d h)))
      (coarse (F.R t) (cell F t (2^h)) d) ≤ load F P t d (2*2^h) := by
  rw [projected,tokenSum,load]
  apply total_mono
  intro i _
  exact Nat.add_le_add (mono parentHit) (mono parentHit)


theorem aboveRoot (a : Alignment F P) (big : F.n < h) (t : α) (d : Bool) :
    load F P t d (2^h) ≤ 0 := by
  suffices hh : load F P t d (2^h) ≤ total F.L (fun _ => 0) by
    simpa [total_const] using hh
  apply total_mono
  intro i hi
  obtain ⟨k,hk,eq⟩ := a.size i hi
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (show k < h by omega)
  have no (e : Bool) : ¬hit F t d (2^h) (P i) e := by
    rintro ⟨_,r,he,hr,_⟩
    have := Nat.mul_le_mul_right (2^h) (show 4 ≤ r by omega)
    omega
  rw [neg (no false),neg (no true)]
  exact Nat.le_refl 0

theorem atParent (a : Alignment F P) (run : Decisions F P) (ht : t ∈ F.L)
    (wait : (P t).size ≤ 2^h) (d : Bool) :
    load F P t d (2*2^h) ≤ 2*(theta d * 2^h) := by
  rw [Nat.mul_left_comm, ← Nat.pow_succ']
  by_cases small : h+1 ≤ F.n
  · have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have lt : (P t).size < 2^(h+1) := by rw [Nat.pow_succ']; omega
    exact Nat.le_of_lt (run.survive t ht d (h+1) small lt)
  · exact Nat.le_trans (aboveRoot a (by omega) t d) (Nat.zero_le _)

/-- Unlike the primitive test, the large-charge term needs each source
only once. Either of the two endpoint indicators suffices to cover it. -/
theorem failed (a : Alignment F P) (run : Decisions F P) (ht : t ∈ F.L) (d : Bool) :
    count F.L (fun i => Row.early (P t) (P i) d) ≤ 2*theta d*(P t).size := by
  have bound : load F P t d (2*(P t).size) ≤ 2*theta d*(P t).size := by
    obtain ⟨k,hk⟩ := a.dyadic ht
    rw [hk,Nat.mul_assoc]
    exact atParent a run ht (Nat.le_of_eq hk) d
  apply Nat.le_trans _ bound
  apply total_mono
  intro i _
  by_cases h : Row.early (P t) (P i) d
  · rw [pos h]
    obtain ⟨r,eq,threshold,bin,e,live'⟩ := h
    have yes : hit F t d (2*(P t).size) (P i) e := by
      rw [a.rect t ht] at live'
      refine ⟨live',r,?_,threshold,?_⟩
      · rw [eq]; ac_rfl
      · rw [twice,← a.cell t ht]
        exact bin
    cases e <;> rw [pos yes] <;> omega
  · rw [neg h]; omega


/-- Passing from the indexed simultaneous tests to the support lists in
the recurrence. This also covers the top scale and the trivial scale 1. -/
theorem schedule (a : Alignment F P) (run : Decisions F P) (ht : t ∈ F.L)
    (rank : ∀ i ∈ F.L, i ≠ t → RankedPair (F.R i) (F.R t)) : Schedule F P t := by
  refine ⟨?_,failed a run ht⟩
  intro d h₀ wait
  have waiting (h : Nat) (le : h₀ ≤ h) : (P t).size ≤ 2^h :=
    Nat.le_trans wait (Nat.pow_le_pow_right (by decide) le)
  refine ⟨supporters P d,records P d,?_⟩
  constructor
  · rintro h _ i hi ⟨he,_,_⟩
    obtain ⟨k,hk,eq⟩ := a.size i hi
    have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_eq (he.symm.trans eq))
    exact Nat.le_trans h' hk
  · exact fun h le _ => sources a rank (waiting h le)
  · exact fun _ _ _ _ _ => inheritFour
  · rintro h _ _ j _ i hi ⟨he,b,sign⟩ eq
    rw [onTest a eq]
    have hp := run.promote i hi b
    rw [he,sign] at hp
    exact hp
  · intro h le top surv
    have lt : (P t).size < 2^h := by
      rcases surv with gt|passed
      · exact Nat.lt_of_le_of_lt wait
          ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr gt)
      · exact Nat.lt_of_lt_of_le (of_decide_eq_true passed)
          (Nat.pow_le_pow_right (by decide) le)
    rw [onTest a (by simp)]
    exact Nat.le_of_lt (run.survive t ht d h top lt)
  · intro h le _
    exact Nat.le_trans (coarseLe F P t d h) (atParent a run ht (waiting h le) d)

end
end ColoringRectangles.Execution
