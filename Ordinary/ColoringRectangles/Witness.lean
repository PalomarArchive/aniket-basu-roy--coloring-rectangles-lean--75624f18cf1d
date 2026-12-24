module

public import ColoringRectangles.Layer
public import ColoringRectangles.Totals

@[expose] public section

/-!
# The vertical witness estimates (Sections 4.1 and 4.2)

The family is an indexed list. Counts include multiplicities. All geometry
is on the natural grid of ranks. The binary search is a function of its
count table. A label system certifies that the chosen witness realizes the
maximum search result and that the root upper count is valid. In particular,
the strict crossing order, the local witness cap, and both two-witness
bounds are consequences, not fields of a label system.
-/

namespace ColoringRectangles.Witness
open ColoringRectangles.Layer

variable {α : Type}

/-- Number of occurrences satisfying the predicate. -/
noncomputable def tally (p : α → Prop) (L : List α) : Nat := by
  classical
  exact (L.filter fun i => decide (p i)).length

@[simp] theorem tally_nil (p : α → Prop) : tally p [] = 0 := rfl

theorem tally_cons (p : α → Prop) (i : α) (L : List α) [Decidable (p i)] :
    tally p (i::L) = tally p L + if p i then 1 else 0 := by
  by_cases hi : p i <;> simp [tally, List.filter_cons, hi]

theorem tally_mono {p q : α → Prop} {L : List α}
    (h : ∀ i ∈ L, p i → q i) : tally p L ≤ tally q L := by
  classical
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := h i (List.mem_cons_self ..)
    rw [tally_cons,tally_cons]
    split <;> split <;> first | omega | simp_all

theorem tally_cover {p q r : α → Prop} {L : List α}
    (h : ∀ i ∈ L, p i → q i ∨ r i) : tally p L ≤ tally q L + tally r L := by
  classical
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := h i (List.mem_cons_self ..)
    rw [tally_cons,tally_cons,tally_cons]
    split <;> split <;> split <;> first | omega | simp_all

theorem tally_add {p q r : α → Prop} {L : List α}
    (h : ∀ i ∈ L, (p i → r i) ∧ (q i → r i) ∧ (p i → ¬q i)) :
    tally p L + tally q L ≤ tally r L := by
  classical
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := h i (List.mem_cons_self ..)
    rw [tally_cons,tally_cons,tally_cons]
    split <;> split <;> split <;> first | omega | simp_all

theorem tally_pos {p : α → Prop} {L : List α} :
    0 < tally p L ↔ ∃ i ∈ L, p i := by
  classical
  simp [tally, List.length_pos_iff, List.filter_eq_nil_iff]

/-- A predicate with a nonempty occurrence list has an extremal occurrence
for any total transitive comparison. -/
theorem extreme {p : α → Prop} {L : List α}
    (better : α → α → Prop)
    (total : ∀ i j, better i j ∨ better j i)
    (trans : ∀ i j k, better i j → better j k → better i k)
    (hne : ∃ i ∈ L, p i) :
    ∃ i ∈ L, p i ∧ ∀ j ∈ L, p j → better i j := by
  induction L with
  | nil => simp at hne
  | cons i L ih =>
    have hii : better i i := (total i i).elim id id
    by_cases he : ∃ j ∈ L, p j
    · obtain ⟨j,hj,pj,bj⟩ := ih he
      by_cases hi : p i ∧ better i j
      · refine ⟨i, by simp, hi.1, ?_⟩
        intro k hk pk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hii
        · exact trans _ _ _ hi.2 (bj k hk pk)
      · refine ⟨j, by simp [hj], pj, ?_⟩
        intro k hk pk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (total _ _).resolve_right (fun h => hi ⟨pk,h⟩)
        · exact bj k hk pk
    · have pi : p i := by
        obtain ⟨j,hj,pj⟩ := hne
        rcases List.mem_cons.mp hj with rfl | hj
        · exact pj
        · exact False.elim (he ⟨j,hj,pj⟩)
      refine ⟨i, by simp, pi, ?_⟩
      intro j hj pj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hii
      · exact False.elim (he ⟨j,hj,pj⟩)

/-- Binary search starting at [a,a+2^n). At a midpoint the test is
D(m) ≥ m. No monotonicity of D(m)-m is required. -/
def search (D : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a =>
    let m := a + 2^n
    if m ≤ D m then search D n m else search D n a

theorem search_range (D : Nat → Nat) (n a : Nat) :
    a ≤ search D n a ∧ search D n a < a+2^n := by
  induction n generalizing a with
  | zero => simp [search]
  | succ n ih =>
    have l := ih a
    have r := ih (a+2^n)
    simp only [search, Nat.pow_succ]
    split <;> omega

theorem search_mono {D E : Nat → Nat} (h : ∀ i, D i ≤ E i) (n a : Nat) :
    search D n a ≤ search E n a := by
  induction n generalizing a with
  | zero => simp [search]
  | succ n ih =>
    have hmid := h (a+2^n)
    have sl := search_range D n a
    have sr := search_range E n (a+2^n)
    simp only [search]
    split <;> split <;> first | apply ih | omega

def start (u W : Nat) : Nat := u / W * W


private theorem visit_current {D : Nat → Nat} {k a : Nat}
    (ha : 2^k ∣ a) (lo : a ≤ D a) (hi : D (a+2^k) < a+2^k) :
    let x := start (search D k a) (2^k)
    x ≤ D x ∧ D (x+2^k) < x+2^k := by
  obtain ⟨b,hb⟩ := ha
  rw [Nat.mul_comm] at hb
  have hr := search_range D k a
  have hd : search D k a / 2^k = b := Nat.div_eq_of_lt_le
    (by rw [← hb]; exact hr.1) (by rw [Nat.succ_mul, ← hb]; exact hr.2)
  simp only [start,hd,← hb]
  exact ⟨lo,hi⟩

theorem visit {D : Nat → Nat} {k n a : Nat} (hkn : k ≤ n)
    (ha : 2^k ∣ a) (lo : a ≤ D a) (hi : D (a+2^n) < a+2^n) :
    let x := start (search D n a) (2^k)
    x ≤ D x ∧ D (x+2^k) < x+2^k := by
  induction n generalizing a with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact visit_current ha lo hi
  | succ n ih =>
    by_cases hk : k = n+1
    · subst k
      exact visit_current ha lo hi
    have hle : k ≤ n := by omega
    simp only [search]
    split
    · apply ih hle (Nat.dvd_add ha (Nat.pow_dvd_pow _ hle)) (by assumption)
      rw [show a+2^n+2^n = a+2^(n+1) by rw [Nat.pow_succ]; omega]
      exact hi
    · exact ih hle ha lo (by omega)

def spans (S T : Rect) : Prop := S.bottom < T.bottom ∧ T.top < S.top
def proper (S T : Rect) : Prop := spans S T ∧ T.left < S.left ∧ S.right < T.right

variable (L : List α) (R : α → Rect) (lab ξ : α → Nat)

noncomputable def count (T : α) (x u : Nat) :=
  tally (fun i => spans (R i) (R T) ∧ (R i).X x ∧ lab i < u) L

structure Labels (n : Nat) : Prop where
  root : ∀ i ∈ L, ∀ x, (R i).X x → count L R lab i x (2^n) < 2^n
  within : ∀ i ∈ L, (R i).X (ξ i)
  attains : ∀ i ∈ L, search (count L R lab i (ξ i)) n 0 = lab i
  greatest : ∀ i ∈ L, ∀ x, (R i).X x → search (count L R lab i x) n 0 ≤ lab i

variable {L R lab ξ} {n : Nat}

theorem count_mono {H T : α} (hc : spans (R H) (R T)) (x u : Nat) :
    count L R lab H x u ≤ count L R lab T x u := by
  apply tally_mono
  rintro i _ ⟨⟨y,z⟩,a,b⟩
  exact ⟨⟨Nat.lt_trans y hc.1,Nat.lt_trans hc.2 z⟩,a,b⟩

theorem visitAt (ls : Labels L R lab ξ n) {T : α} (ht : T ∈ L) {x : Nat}
    (hx : (R T).X x) {k : Nat} (hk : k ≤ n) :
    let a := start (search (count L R lab T x) n 0) (2^k)
    a ≤ count L R lab T x a ∧ count L R lab T x (a+2^k) < a+2^k := by
  exact visit hk (Nat.dvd_zero _) (Nat.zero_le _) (by simpa using ls.root T ht x hx)

theorem visitUnit (ls : Labels L R lab ξ n) {T : α} (ht : T ∈ L) {x : Nat}
    (hx : (R T).X x) :
    let a := search (count L R lab T x) n 0
    a ≤ count L R lab T x a ∧ count L R lab T x (a+1) < a+1 := by
  simpa [start] using visitAt ls ht hx (Nat.zero_le n)

theorem strict (ls : Labels L R lab ξ n)
    {H T : α} (hh : H ∈ L) (ht : T ∈ L) (hc : proper (R H) (R T)) :
    lab H < search (count L R lab T (ξ H)) n 0 ∧
    search (count L R lab T (ξ H)) n 0 ≤ lab T := by
  have wx := ls.within H hh
  have xt : (R T).X (ξ H) :=
    ⟨Nat.le_trans (Nat.le_of_lt hc.2.1) wx.1,Nat.le_trans wx.2 (Nat.le_of_lt hc.2.2)⟩
  refine ⟨?_,ls.greatest T ht _ xt⟩
  have hle := search_mono (count_mono (L:=L) (lab:=lab) hc.1 (ξ H)) n 0
  rw [ls.attains H hh] at hle
  apply Nat.lt_of_le_of_ne hle
  intro he
  have vh := visitUnit ls hh wx
  have vt := visitUnit ls ht xt
  simp only [ls.attains H hh, ← he] at vh vt
  have one : 0 < tally (fun i => i = H) L := tally_pos.mpr ⟨H,hh,rfl⟩
  have hboth : count L R lab H (ξ H) (lab H) + tally (fun i => i = H) L ≤
      count L R lab T (ξ H) (lab H + 1) := by
    apply tally_add
    intro i _
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨y,z⟩,a,b⟩
      exact ⟨⟨Nat.lt_trans y hc.1.1,Nat.lt_trans hc.1.2 z⟩,a,by omega⟩
    · rintro rfl
      exact ⟨hc.1,wx,by omega⟩
    · rintro ⟨_,_,h⟩ rfl
      exact (Nat.lt_irrefl _) h
  omega


variable (R lab)

def atCell (T : α) (a W : Nat) (i : α) : Prop :=
  a ≤ lab i ∧ lab i < a+W ∧ spans (R i) (R T)

def source (T : α) (a W : Nat) (i : α) : Prop :=
  atCell R lab T a W i ∧ (R T).left < (R i).left ∧ (R i).right < (R T).right

variable (L ξ)
def witnessCap (T : α) (a W B : Nat) : Prop :=
  ∀ i ∈ L, source R lab T a W i →
    tally (fun j => atCell R lab T a W j ∧ (R j).X (ξ i)) L < B

variable {R lab L ξ}

theorem source.properCross {T i : α} {a W : Nat} (h : source R lab T a W i) :
    proper (R i) (R T) := ⟨h.1.2.2,h.2⟩

theorem start_mono {u v W : Nat} (hw : 0 < W) (huv : u ≤ v) :
    start u W ≤ start v W := by
  apply Nat.mul_le_mul_right
  apply (Nat.le_div_iff_mul_le hw).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_div_le ..) huv

/-- For the cell of index c and a target at most j cells to its right,
all cell members spanning the target vertically at ξ(H) cost < (j+1)W.
The target need not be in the last permitted cell. -/
theorem witnessBound (ls : Labels L R lab ξ n)
    {T : α} (ht : T ∈ L) {k c j W : Nat} (hk : k ≤ n) (hw : W = 2^k)
    (hu : lab T < (c+j+1)*W) :
    witnessCap L R lab ξ T (c*W) W ((j+1)*W) := by
  intro H hh hs
  have hc := hs.properCross
  have wx := ls.within H hh
  have xt : (R T).X (ξ H) :=
    ⟨Nat.le_trans (Nat.le_of_lt hc.2.1) wx.1,Nat.le_trans wx.2 (Nat.le_of_lt hc.2.2)⟩
  have hp : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  have hdiv : lab H / W = c :=
    Nat.div_eq_of_lt_le hs.1.1 (by rw [Nat.succ_mul]; exact hs.1.2.1)
  have hcell : start (lab H) W = c*W := by rw [start,hdiv]
  have hlow := (visitAt ls hh wx hk).1
  simp only [ls.attains H hh,← hw,hcell] at hlow
  let u := search (count L R lab T (ξ H)) n 0
  let b := start u W+W
  have hub : count L R lab T (ξ H) b < b := by
    have v := (visitAt ls ht xt hk).2
    rw [← hw] at v
    exact v
  have ord := strict ls hh ht hc
  have hlu : lab H ≤ u := Nat.le_of_lt ord.1
  have ha : c*W + W ≤ b := Nat.add_le_add_right
    (hcell ▸ start_mono hp hlu : c*W ≤ start u W) W
  have hmax : b ≤ c*W + (j+1)*W := by
    have hu' : u < (c+j+1)*W := Nat.lt_of_le_of_lt ord.2 hu
    have hdiv' : u/W ≤ c+j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hu')
    have hmul := Nat.mul_le_mul_right W hdiv'
    rw [Nat.add_mul] at hmul
    unfold b start
    rw [Nat.add_mul j, Nat.one_mul]
    omega
  have hl : c*W ≤ count L R lab T (ξ H) (c*W) :=
    Nat.le_trans hlow (count_mono hc.1 _ _)
  have hboth : count L R lab T (ξ H) (c*W) +
      tally (fun i => atCell R lab T (c*W) W i ∧ (R i).X (ξ H)) L ≤
      count L R lab T (ξ H) b := by
    apply tally_add
    intro i _
    refine ⟨?_,?_,?_⟩
    · rintro ⟨y,x,t⟩
      exact ⟨y,x,by omega⟩
    · rintro ⟨⟨_,t,y⟩,x⟩
      exact ⟨y,x,by omega⟩
    · rintro ⟨_,_,t⟩ ⟨⟨t',_,_⟩,_⟩
      omega
  omega


/-- Two witnesses suffice whenever each counted rectangle meets x in
projection and also contains in projection *some* witness. It need not
itself be a proper source. This version also applies to side supporters. -/
theorem twoWitnesses {T : α} {a W B : Nat} (cap : witnessCap L R lab ξ T a W B)
    (pos : 0 < B) {x : Nat} {p : α → Prop}
    (h : ∀ i ∈ L, p i → atCell R lab T a W i ∧ (R i).X x ∧
      ∃ j ∈ L, source R lab T a W j ∧ (R i).X (ξ j)) :
    tally p L < 2*B := by
  let left := fun j => source R lab T a W j ∧ ξ j ≤ x
  let right := fun j => source R lab T a W j ∧ x ≤ ξ j
  let group := fun (g : α → Prop) i => p i ∧ ∃ j ∈ L, g j ∧ (R i).X (ξ j)
  have cover : tally p L ≤ tally (group left) L + tally (group right) L := by
    apply tally_cover
    intro i hi pi
    obtain ⟨j,hj,sj,xj⟩ := (h i hi pi).2.2
    rcases Nat.le_total (ξ j) x with hle | hge
    · exact Or.inl ⟨pi,j,hj,⟨sj,hle⟩,xj⟩
    · exact Or.inr ⟨pi,j,hj,⟨sj,hge⟩,xj⟩
  have hl : tally (group left) L < B := by
    by_cases hl : ∃ j ∈ L, left j
    · obtain ⟨k,hk,lk,bk⟩ := extreme (fun k j => ξ j ≤ ξ k)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ u v => Nat.le_trans v u) hl
      refine Nat.lt_of_le_of_lt (tally_mono ?_) (cap k hk lk.1)
      rintro i hi ⟨pi,j,hj,lj,xj⟩
      obtain ⟨ai,xi,_⟩ := h i hi pi
      exact ⟨ai,Nat.le_trans xj.1 (bk j hj lj),Nat.le_trans lk.2 xi.2⟩
    · by_cases he : 0 < tally (group left) L
      · obtain ⟨_,_,_,j,hj,lj,_⟩ := tally_pos.mp he
        exact False.elim (hl ⟨j,hj,lj⟩)
      · omega
  have hr : tally (group right) L < B := by
    by_cases hr : ∃ j ∈ L, right j
    · obtain ⟨k,hk,rk,bk⟩ := extreme (fun k j => ξ k ≤ ξ j)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ u v => Nat.le_trans u v) hr
      refine Nat.lt_of_le_of_lt (tally_mono ?_) (cap k hk rk.1)
      rintro i hi ⟨pi,j,hj,rj,xj⟩
      obtain ⟨ai,xi,_⟩ := h i hi pi
      exact ⟨ai,Nat.le_trans xi.1 rk.2,Nat.le_trans (bk j hj rj) xj.2⟩
    · by_cases he : 0 < tally (group right) L
      · obtain ⟨_,_,_,j,hj,rj,_⟩ := tally_pos.mp he
        exact False.elim (hr ⟨j,hj,rj⟩)
      · omega
  omega

/-- Lemma 10(a), with the strict bound obtained in the proof. -/
theorem twoWitnessesAt {T : α} {a W B : Nat} (cap : witnessCap L R lab ξ T a W B)
    (pos : 0 < B) (within : ∀ i ∈ L, (R i).X (ξ i)) {x : Nat} {p : α → Prop}
    (h : ∀ i ∈ L, p i → source R lab T a W i ∧ (R i).X x) :
    tally p L < 2*B := by
  apply twoWitnesses cap pos (x:=x)
  intro i hi pi
  obtain ⟨si,xi⟩ := h i hi pi
  exact ⟨si.1,xi,i,hi,si,within i hi⟩

/-- Supporters of a horizontal side at height e through a specified point
(x,y), within a fixed label cell. The x-coordinate of the side contact
can be chosen as x itself. -/
def supporters (R : α → Rect) (lab : α → Nat) (a W x y e : Nat) (i : α) : Prop :=
  a ≤ lab i ∧ lab i < a+W ∧ (R i).atPoint x y ∧ (R i).Y e

def pass (L : List α) (R : α → Rect) (lab : α → Nat) (a W x y : Nat) (H : α) : Prop :=
  (R H).atPoint x y ∧
  8*W ≤ tally (supporters R lab a W x y (R H).bottom) L ∧
  8*W ≤ tally (supporters R lab a W x y (R H).top) L

/-- An interior test point cannot have a passing set of opposite-side
supporters when its height misses the target. -/
theorem testPointOutside {T : α} {a W B : Nat} (cap : witnessCap L R lab ξ T a W B)
    (pos : 0 < B) (small : 2*B ≤ 8*W) (within : ∀ i ∈ L, (R i).X (ξ i))
    {u v H : α} (hu : u ∈ L) (hv : v ∈ L)
    (su : source R lab T a W u) (sv : source R lab T a W v)
    (sh : source R lab T a W H) {x y : Nat}
    (hp : pass L R lab a W x y H) (hout : ¬(R T).Y y) :
    x ≤ ξ u ∨ ξ v ≤ x := by
  by_cases le : x ≤ ξ u
  · exact Or.inl le
  by_cases ge : ξ v ≤ x
  · exact Or.inr ge
  have xlo := within u hu
  have xhi := within v hv
  have witness : ∀ i ∈ L, atCell R lab T a W i → (R i).X x →
      ∃ j ∈ L, source R lab T a W j ∧ (R i).X (ξ j) := by
    intro i hi ai xi
    by_cases ll : (R T).left < (R i).left
    · by_cases rr : (R i).right < (R T).right
      · exact ⟨i,hi,⟨ai,ll,rr⟩,within i hi⟩
      · refine ⟨v,hv,sv,?_⟩
        have := sv.2.2
        unfold Rect.X at *
        omega
    · refine ⟨u,hu,su,?_⟩
      have := su.2.1
      unfold Rect.X at *
      omega
  have few : ∀ e, (∀ i ∈ L, supporters R lab a W x y e i → spans (R i) (R T)) →
      tally (supporters R lab a W x y e) L < 8*W := by
    intro e h
    apply Nat.lt_of_lt_of_le _ small
    apply twoWitnesses cap pos (x:=x)
    intro i hi si
    have ai : atCell R lab T a W i := ⟨si.1,si.2.1,h i hi si⟩
    exact ⟨ai,si.2.2.1.1,witness i hi ai si.2.2.1.1⟩
  have spanH := sh.1.2.2
  unfold spans at spanH
  unfold Rect.Y at hout
  by_cases above : (R T).top < y
  · apply False.elim
    apply Nat.not_lt_of_le hp.2.1
    apply few
    rintro i _ ⟨_,_,⟨_,iy⟩,ie⟩
    unfold Rect.Y at iy ie
    unfold spans
    omega
  · apply False.elim
    apply Nat.not_lt_of_le hp.2.2
    apply few
    rintro i _ ⟨_,_,⟨_,iy⟩,ie⟩
    unfold Rect.Y at iy ie
    unfold spans
    omega


/-- Lemma 10(b). The extremal witnesses come from all proper sources,
including those that did not pass or did not retain their arrow.
Only the marked point for the counted sources is used. -/
theorem twoWitnessesOutside {T : α} {a W B : Nat} (cap : witnessCap L R lab ξ T a W B)
    (pos : 0 < B) (small : 2*B ≤ 8*W) (within : ∀ i ∈ L, (R i).X (ξ i))
    {p : α → Prop}
    (h : ∀ i ∈ L, p i → source R lab T a W i ∧
      ∃ x y, pass L R lab a W x y i ∧ ¬(R T).Y y) :
    tally p L < 2*B := by
  by_cases ne : 0 < tally p L
  · have existsSource : ∃ i ∈ L, source R lab T a W i := by
      obtain ⟨i,hi,pi⟩ := tally_pos.mp ne
      exact ⟨i,hi,(h i hi pi).1⟩
    obtain ⟨u,hu,su,bu⟩ := extreme (fun k j => ξ k ≤ ξ j)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ x y => Nat.le_trans x y) existsSource
    obtain ⟨v,hv,sv,bv⟩ := extreme (fun k j => ξ j ≤ ξ k)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ x y => Nat.le_trans y x) existsSource
    have both := Nat.add_lt_add (cap u hu su) (cap v hv sv)
    rw [Nat.two_mul]
    apply Nat.lt_of_le_of_lt _ both
    apply tally_cover
    intro H hh ph
    obtain ⟨sh,x,y,hp,hout⟩ := h H hh ph
    have w := within H hh
    rcases testPointOutside cap pos small within hu hv su sv sh hp hout with lo | hi
    · exact Or.inl ⟨sh.1,Nat.le_trans hp.1.1.1 lo,Nat.le_trans (bu H hh sh) w.2⟩
    · exact Or.inr ⟨sh.1,Nat.le_trans w.1 (bv H hh sh),Nat.le_trans hi hp.1.1.2⟩
  · omega

/-- Direct form of the cap at a horizontal coordinate for labels
produced by the binary search. -/
theorem atBound (ls : Labels L R lab ξ n)
    {T : α} (ht : T ∈ L) {k c j W : Nat} (hk : k ≤ n) (hw : W = 2^k)
    (hu : lab T < (c+j+1)*W) {x : Nat} {p : α → Prop}
    (h : ∀ i ∈ L, p i → source R lab T (c*W) W i ∧ (R i).X x) :
    tally p L < 2*((j+1)*W) := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  exact twoWitnessesAt (witnessBound ls ht hk hw hu)
    (Nat.mul_pos (Nat.succ_pos _) pos) ls.within h

/-- Direct bound for the retained vertical proper base sources. -/
theorem outsideBound (ls : Labels L R lab ξ n)
    {T : α} (ht : T ∈ L) {k c j W : Nat} (hk : k ≤ n) (hw : W = 2^k)
    (hu : lab T < (c+j+1)*W) (hj : j ≤ 3) {p : α → Prop}
    (h : ∀ i ∈ L, p i → source R lab T (c*W) W i ∧
      ∃ x y, pass L R lab (c*W) W x y i ∧ ¬(R T).Y y) :
    tally p L < 2*((j+1)*W) := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  have small : 2*((j+1)*W) ≤ 8*W := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right W (by omega)
  exact twoWitnessesOutside (witnessBound ls ht hk hw hu)
    (Nat.mul_pos (Nat.succ_pos _) pos) small ls.within h


/-- For a collection ordered by a key, the union of the strict tails
having fewer than m weak predecessors has itself fewer than m elements.
Ties may occur. The maximal qualifying key witnesses the bound. -/
theorem thinRanks {p : α → Prop} {m : Nat} (pm : 0 < m) (key : α → Nat) :
    tally (fun i => p i ∧ tally (fun j => p j ∧ key j ≤ key i) L < m) L < m := by
  by_cases h : 0 < tally (fun i => p i ∧ tally (fun j => p j ∧ key j ≤ key i) L < m) L
  · obtain ⟨i,_,pi,bi⟩ := extreme (fun i j => key j ≤ key i)
      (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans b a) (tally_pos.mp h)
    apply Nat.lt_of_le_of_lt _ pi.2
    apply tally_mono
    exact fun j hj pj => ⟨pj.1,bi j hj pj⟩
  · omega

theorem thinRanksRev {p : α → Prop} {m : Nat} (pm : 0 < m) (key : α → Nat) :
    tally (fun i => p i ∧ tally (fun j => p j ∧ key i ≤ key j) L < m) L < m := by
  by_cases h : 0 < tally (fun i => p i ∧ tally (fun j => p j ∧ key i ≤ key j) L < m) L
  · obtain ⟨i,_,pi,bi⟩ := extreme (fun i j => key i ≤ key j)
      (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans a b) (tally_pos.mp h)
    apply Nat.lt_of_le_of_lt _ pi.2
    apply tally_mono
    exact fun j hj pj => ⟨pj.1,bi j hj pj⟩
  · omega

/-- Lemma 9 for a common point and a cell. Even a local failure to pass
at the test point suffices. Every member has either too few bottom
supporters or too few top supporters. This yields a strict inequality. -/
theorem cellDepth {a W x y : Nat} (pos : 0 < W) {p : α → Prop}
    (h : ∀ i ∈ L, p i → a ≤ lab i ∧ lab i < a+W ∧ (R i).atPoint x y ∧
      ¬pass L R lab a W x y i) : tally p L < 16*W := by
  have hw : 0 < 8*W := by omega
  have lo := thinRanks (p:=p) (L:=L) hw (fun i => (R i).bottom)
  have hi := thinRanksRev (p:=p) (L:=L) hw (fun i => (R i).top)
  rw [show 16*W = 8*W + 8*W by omega]
  apply Nat.lt_of_le_of_lt _ (Nat.add_lt_add lo hi)
  apply tally_cover
  intro H hh ph
  obtain ⟨_,_,xh,fail⟩ := h H hh ph
  by_cases low : tally (fun j => p j ∧ (R j).bottom ≤ (R H).bottom) L < 8*W
  · exact Or.inl ⟨ph,low⟩
  by_cases high : tally (fun j => p j ∧ (R H).top ≤ (R j).top) L < 8*W
  · exact Or.inr ⟨ph,high⟩
  apply False.elim
  apply fail
  refine ⟨xh, Nat.le_trans (Nat.le_of_not_lt low) ?_, Nat.le_trans (Nat.le_of_not_lt high) ?_⟩
  · apply tally_mono
    rintro i hi ⟨pi,ly⟩
    obtain ⟨a1,a2,xi,_⟩ := h i hi pi
    exact ⟨a1,a2,xi,ly,Nat.le_trans xh.2.1 xi.2.2⟩
  · apply tally_mono
    rintro i hi ⟨pi,uy⟩
    obtain ⟨a1,a2,xi,_⟩ := h i hi pi
    exact ⟨a1,a2,xi,Nat.le_trans xi.2.1 xh.2.2,uy⟩

/-- If the initial scale is chosen at least as large as every passing
scale, the initial scales at most W in a W-cell have depth below 32W.
This is the parent-cell argument, with the parent supplied explicitly. -/
theorem parentDepth {b a W x y : Nat} (pos : 0 < W) (ba : b ≤ a) (ab : a+W ≤ b+2*W)
    {r : α → Nat}
    (passing : ∀ i ∈ L, b ≤ lab i → lab i < b+2*W → pass L R lab b (2*W) x y i → 2*W ≤ r i)
    {p : α → Prop} (h : ∀ i ∈ L, p i → a ≤ lab i ∧ lab i < a+W ∧
      (R i).atPoint x y ∧ r i ≤ W) : tally p L < 32*W := by
  rw [show 32*W = 16*(2*W) by omega]
  apply cellDepth (a:=b) (R:=R) (lab:=lab) (x:=x) (y:=y) (by omega)
  intro i hi pi
  obtain ⟨le,lt,xy,rr⟩ := h i hi pi
  refine ⟨by omega,by omega,xy,?_⟩
  intro pf
  have := passing i hi (by omega) (by omega) pf
  omega


/-! ## Existence of the labels from a point-depth bound

For every tentative label function, form a new one by maximizing the
search over the finite horizontal rank interval. Iterating this update
stabilizes in at most one more than the largest height. The proof uses
only that vertical spanning is strictly height-increasing.
-/

theorem count_congr {f g : α → Nat} {T : α}
    (h : ∀ i ∈ L, spans (R i) (R T) → f i = g i) (x : Nat) :
    count L R f T x = count L R g T x := by
  funext u
  apply Nat.le_antisymm
  · apply tally_mono
    rintro i hi ⟨si,xi,fi⟩
    exact ⟨si,xi,(h i hi si) ▸ fi⟩
  · apply tally_mono
    rintro i hi ⟨si,xi,gi⟩
    exact ⟨si,xi,(h i hi si).symm ▸ gi⟩

variable (L R lab n)

theorem maximizer (T : α) : ∃ z, (R T).X z ∧
    ∀ x, (R T).X x → search (count L R lab T x) n 0 ≤ search (count L R lab T z) n 0 := by
  have ex : ∃ x ∈ List.range ((R T).right+1), (R T).X x :=
    ⟨(R T).left,List.mem_range.mpr (Nat.lt_succ_of_le (R T).widthOK),Nat.le_refl _,(R T).widthOK⟩
  obtain ⟨z,_,hz,hmax⟩ := extreme
    (fun z x => search (count L R lab T x) n 0 ≤ search (count L R lab T z) n 0)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans b a) ex
  exact ⟨z,hz,fun x hx => hmax x (List.mem_range.mpr (Nat.lt_succ_of_le hx.2)) hx⟩

noncomputable def chooseX (T : α) : Nat := Classical.choose (maximizer L R lab n T)
noncomputable def advance (T : α) : Nat := search (count L R lab T (chooseX L R lab n T)) n 0

theorem chooseX_spec (T : α) :
    (R T).X (chooseX L R lab n T) ∧
    ∀ x, (R T).X x → search (count L R lab T x) n 0 ≤ advance L R lab n T :=
  Classical.choose_spec (maximizer L R lab n T)

variable {L R lab n}

theorem advance_congr {f g : α → Nat} {T : α}
    (h : ∀ i ∈ L, spans (R i) (R T) → f i = g i) :
    advance L R f n T = advance L R g n T := by
  have hf := chooseX_spec L R f n T
  have hg := chooseX_spec L R g n T
  apply Nat.le_antisymm
  · have he := hg.2 _ hf.1
    rw [← count_congr h] at he
    exact he
  · have he := hf.2 _ hg.1
    rw [count_congr h] at he
    exact he

def height (S : Rect) := S.top - S.bottom

theorem spans_higher {S T : Rect} (h : spans S T) : height T < height S := by
  have := T.heightOK
  unfold height
  unfold spans at h
  omega

noncomputable def iterate (L : List α) (R : α → Rect) (n : Nat) : Nat → (α → Nat)
  | 0 => fun _ => 0
  | s+1 => advance L R (iterate L R n s) n

theorem stable {M : Nat} (bound : ∀ i ∈ L, height (R i) ≤ M)
    (n s : Nat) (T : α) (ht : T ∈ L) (hs : M < height (R T) + s) :
    advance L R (iterate L R n s) n T = iterate L R n s T := by
  induction s generalizing T with
  | zero =>
    have := bound T ht
    omega
  | succ s ih =>
    rw [iterate]
    apply advance_congr
    intro i hi si
    have := spans_higher si
    exact ih i hi (by omega)

theorem heightBound (L : List α) (R : α → Rect) : ∃ M, ∀ i ∈ L, height (R i) ≤ M := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨M,b⟩ := ih
    refine ⟨max (height (R i)) M,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (b j hj) (Nat.le_max_right _ _)

/-- A point-depth hypothesis supplies the upper inequality at the root,
by counting all vertical spanners together with the target itself. -/
theorem rootBound {N : Nat}
    (depth : ∀ x y, tally (fun i => (R i).atPoint x y) L ≤ N)
    (lab : α → Nat) (T : α) (ht : T ∈ L) (x : Nat) (hx : (R T).X x) :
    count L R lab T x N < N := by
  have one : 0 < tally (fun i => i = T) L := tally_pos.mpr ⟨T,ht,rfl⟩
  have hc : count L R lab T x N + tally (fun i => i = T) L ≤ N := by
    apply Nat.le_trans _ (depth x (R T).bottom)
    apply tally_add
    intro i _
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨lo,hi⟩,xi,_⟩
      exact ⟨xi,Nat.le_of_lt lo,Nat.le_trans (R T).heightOK (Nat.le_of_lt hi)⟩
    · rintro rfl
      exact ⟨hx,Nat.le_refl _,(R i).heightOK⟩
    · rintro ⟨⟨lo,_⟩,_,_⟩ rfl
      exact (Nat.lt_irrefl _) lo
  omega

theorem labelsExist
    (depth : ∀ x y, tally (fun i => (R i).atPoint x y) L ≤ 2^n) :
    ∃ lab ξ, Labels L R lab ξ n := by
  obtain ⟨M,hM⟩ := heightBound L R
  let f := iterate L R n (M+1)
  have hs : ∀ i ∈ L, advance L R f n i = f i :=
    fun i hi => stable hM n (M+1) i hi (by omega)
  refine ⟨f,chooseX L R f n,rootBound depth f,?_,?_,?_⟩
  · exact fun i _ => (chooseX_spec L R f n i).1
  · exact hs
  · intro i hi x hx
    exact Nat.le_trans ((chooseX_spec L R f n i).2 x hx) (Nat.le_of_eq (hs i hi))


/-! ## Choosing the largest passing scale and the common mark height -/

/-- Every initial size has a point, including the unit fallback. -/
structure Initial (L : List α) (R : α → Rect) (lab : α → Nat) (n : Nat)
    (r z y : α → Nat) : Prop where
  scale : ∀ H ∈ L, ∃ k ≤ n, r H = 2^k
  loc : ∀ H ∈ L, (R H).atPoint (z H) (y H)
  passes : ∀ H ∈ L, 1 < r H →
    pass L R lab (start (lab H) (r H)) (r H) (z H) (y H) H
  maximal : ∀ H ∈ L, ∀ k ≤ n, ∀ x y',
    pass L R lab (start (lab H) (2^k)) (2^k) x y' H → 2^k ≤ r H

theorem initialExist (L : List α) (R : α → Rect) (lab : α → Nat) (n : Nat) :
    ∃ r z y, Initial L R lab n r z y := by
  let good := fun (H : α) (k : Nat) =>
    ∃ x y, (R H).atPoint x y ∧
      (1 < 2^k → pass L R lab (start (lab H) (2^k)) (2^k) x y H)
  have choice : ∀ H : α, ∃ k, k ≤ n ∧ good H k ∧ ∀ l ≤ n, good H l → l ≤ k := by
    intro H
    have e : ∃ l ∈ List.range (n+1), good H l := by
      refine ⟨0,by simp,(R H).left,(R H).bottom,?_,by simp⟩
      exact ⟨⟨Nat.le_refl _,(R H).widthOK⟩,⟨Nat.le_refl _,(R H).heightOK⟩⟩
    obtain ⟨k,hk,gk,mk⟩ := extreme (fun k l : Nat => l ≤ k)
      (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans b a) e
    exact ⟨k,Nat.le_of_lt_succ (List.mem_range.mp hk),gk,
      fun l hl => mk l (List.mem_range.mpr (Nat.lt_succ_of_le hl))⟩
  let K := fun H => Classical.choose (choice H)
  have ge : ∀ H, good H (K H) := fun H => (Classical.choose_spec (choice H)).2.1
  let z := fun H => Classical.choose (ge H)
  let y := fun H => Classical.choose (Classical.choose_spec (ge H))
  refine ⟨fun H => 2^(K H),z,y,?_,?_,?_,?_⟩
  · exact fun H _ => ⟨K H,(Classical.choose_spec (choice H)).1,rfl⟩
  · exact fun H _ => (Classical.choose_spec (Classical.choose_spec (ge H))).1
  · exact fun H _ => (Classical.choose_spec (Classical.choose_spec (ge H))).2
  · intro H _ k hk x y' hp
    have g : good H k := ⟨x,y',hp.1,fun _ => hp⟩
    exact Nat.pow_le_pow_right (by decide) ((Classical.choose_spec (choice H)).2.2 k hk g)

variable {r z y : α → Nat}

theorem initialOutside (ls : Labels L R lab ξ n) (init : Initial L R lab n r z y)
    {T : α} (ht : T ∈ L) {k c j W : Nat} (hk : k ≤ n) (hw : W = 2^k)
    (hw1 : 1 < W) (hu : lab T < (c+j+1)*W) (hj : j ≤ 3) {p : α → Prop}
    (h : ∀ i ∈ L, p i → source R lab T (c*W) W i ∧ r i = W ∧ ¬(R T).Y (y i)) :
    tally p L < 2*((j+1)*W) := by
  apply outsideBound ls ht hk hw hu hj
  intro i hi pi
  obtain ⟨si,ri,yi⟩ := h i hi pi
  have hp := init.passes i hi (by omega)
  have hdiv : lab i / W = c :=
    Nat.div_eq_of_lt_le si.1.1 (by rw [Nat.succ_mul]; exact si.1.2.1)
  rw [ri,start,hdiv] at hp
  exact ⟨si,z i,y i,hp,yi⟩

/-- Label cell indexed by c, including widths above the search root. -/
theorem initialDepth (init : Initial L R lab n r z y)
    (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ 2^n)
    {c k x v W : Nat} (hw : W = 2^k) {p : α → Prop}
    (h : ∀ i ∈ L, p i → lab i / W = c ∧ (R i).atPoint x v ∧ r i < W) :
    tally p L < 16*W := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  by_cases hk : k ≤ n
  · apply cellDepth (R:=R) (lab:=lab) (a:=c*W) (x:=x) (y:=v) pos
    intro i hi pi
    obtain ⟨hc,xy,ri⟩ := h i hi pi
    have lb : c*W ≤ lab i := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq hc.symm)
    have ub : lab i < (c+1)*W := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [Nat.succ_mul] at ub
    refine ⟨lb,ub,xy,?_⟩
    intro pf
    have ph := init.maximal i hi k hk x v
    rw [← hw,start,hc] at ph
    exact (Nat.not_lt_of_le (ph pf)) ri
  · have upper : tally p L ≤ 2^n :=
      Nat.le_trans (tally_mono (fun i hi pi => (h i hi pi).2.1)) (depth x v)
    have hn : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem initialParentDepth (init : Initial L R lab n r z y)
    (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ 2^n)
    {c k x v W : Nat} (hw : W = 2^k) {p : α → Prop}
    (h : ∀ i ∈ L, p i → lab i / W = c ∧ (R i).atPoint x v ∧ r i ≤ W) :
    tally p L < 32*W := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  rw [show 32*W = 16*(W*2) by omega]
  apply initialDepth init depth (c:=c/2) (x:=x) (v:=v)
    (show W*2 = 2^(k+1) by rw [Nat.pow_succ,hw])
  intro i hi pi
  obtain ⟨hc,xy,ri⟩ := h i hi pi
  exact ⟨by rw [← Nat.div_div_eq_div_mul,hc],xy,by omega⟩


/-! ## Margin for bases and depth of the assigned intervals -/

theorem labelDepth (ls : Labels L R lab ξ n)
    {ω : Nat} (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ ω)
    {i : α} (hi : i ∈ L) : lab i < ω := by
  have hlo := (visitUnit ls hi (ls.within i hi)).1
  rw [ls.attains i hi] at hlo
  by_cases lt : lab i < ω
  · exact lt
  · have eqn : tally (fun j => (R j).atPoint (ξ i) (R i).bottom) L ≤ ω :=
      depth _ _
    have add :
        count L R lab i (ξ i) (lab i) + tally (fun j => j = i) L ≤ ω := by
      apply Nat.le_trans _ eqn
      apply tally_add
      intro j _
      refine ⟨?_,?_,?_⟩
      · rintro ⟨⟨a,b⟩,hx,_⟩
        exact ⟨hx,Nat.le_of_lt a,Nat.le_trans (R i).heightOK (Nat.le_of_lt b)⟩
      · rintro rfl
        exact ⟨ls.within _ hi,Nat.le_refl _,(R j).heightOK⟩
      · rintro ⟨⟨a,_⟩,_,_⟩ rfl
        exact (Nat.lt_irrefl _) a
    have one : 0 < tally (fun j => j = i) L := tally_pos.mpr ⟨i,hi,rfl⟩
    omega

/-- The first part of Lemma 11. At a passing point in a cell [a,a+W)
there is room for four widths from a to the upper depth bound. -/
theorem baseMargin (ls : Labels L R lab ξ n)
    {ω : Nat} (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ ω)
    {k W c x v : Nat} (hk : k ≤ n) (hw : W = 2^k)
    {p : α → Prop} (many : 8*W ≤ tally p L)
    (h : ∀ i ∈ L, p i → lab i / W = c ∧ (R i).atPoint x v) :
    c*W + 4*W ≤ ω := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  let left := fun i => p i ∧ ξ i ≤ x
  let right := fun i => p i ∧ x ≤ ξ i
  have cover : tally p L ≤ tally left L + tally right L := by
    apply tally_cover
    intro i _ pi
    exact (Nat.le_total (ξ i) x).imp (fun a => ⟨pi,a⟩) (fun b => ⟨pi,b⟩)
  have packed : ∃ i ∈ L, p i ∧
      4*W ≤ tally (fun j => p j ∧ (R j).X (ξ i)) L := by
    by_cases large : 4*W ≤ tally left L
    · obtain ⟨i,hi,li,mi⟩ := extreme (fun i j => ξ j ≤ ξ i)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans b a)
        (tally_pos.mp (show 0 < tally left L by omega))
      refine ⟨i,hi,li.1,Nat.le_trans large (tally_mono ?_)⟩
      intro j hj lj
      exact ⟨lj.1,Nat.le_trans (ls.within j hj).1 (mi j hj lj),
        Nat.le_trans li.2 (h j hj lj.1).2.1.2⟩
    · have big : 4*W ≤ tally right L := by omega
      obtain ⟨i,hi,ri,mi⟩ := extreme (fun i j => ξ i ≤ ξ j)
        (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans a b)
        (tally_pos.mp (show 0 < tally right L by omega))
      refine ⟨i,hi,ri.1,Nat.le_trans big (tally_mono ?_)⟩
      intro j hj rj
      exact ⟨rj.1,Nat.le_trans (h j hj rj.1).2.1.1 ri.2,
        Nat.le_trans (mi j hj rj) (ls.within j hj).2⟩
  obtain ⟨i,hi,pi,h4⟩ := packed
  have low := (visitAt ls hi (ls.within i hi) hk).1
  obtain ⟨ci,xi⟩ := h i hi pi
  rw [ls.attains i hi,← hw,start,ci] at low
  refine Nat.le_trans (Nat.add_le_add low h4) (Nat.le_trans (tally_add ?_) (depth (ξ i) v))
  intro j hj
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨lo,up⟩,xj,_⟩
    exact ⟨xj, Nat.le_trans (Nat.le_of_lt lo) xi.2.1, Nat.le_trans xi.2.2 (Nat.le_of_lt up)⟩
  · rintro ⟨pj,xj⟩
    exact ⟨xj,(h j hj pj).2.2⟩
  · rintro ⟨_,_,lt⟩ ⟨pj,_⟩
    exact (Nat.not_lt_of_le ((Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq (h j hj pj).1.symm))) lt

theorem initialMargin (ls : Labels L R lab ξ n)
    (init : Initial L R lab n r z y)
    {ω : Nat} (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ ω)
    {H : α} (hh : H ∈ L) (size : 1 < r H) :
    start (lab H) (r H) + 4*r H ≤ ω := by
  obtain ⟨k,hk,hw⟩ := init.scale H hh
  have hp := init.passes H hh size
  apply baseMargin ls depth (c:=lab H / r H) (x:=z H) (v:=y H) hk hw hp.2.1
  intro i _ hi
  exact ⟨Nat.div_eq_of_lt_le hi.1 (by rw [Nat.succ_mul]; exact hi.2.1),hi.2.2.1⟩


theorem bounds (u W : Nat) (hw : 0 < W) :
    start u W ≤ u ∧ u < start u W + W := by
  refine ⟨by rw [start,Nat.mul_comm]; exact Nat.mul_div_le ..,?_⟩
  unfold start
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)

theorem dyadicStep {s W h k : Nat} (hs : s = 2^h) (hw : W = 2^k)
    (lt : s < W) : 2*s ≤ W := by
  have hlt : h < k := by
    by_cases le : k ≤ h
    · have hp : 2^k ≤ 2^h := Nat.pow_le_pow_right (by decide) le
      omega
    · omega
  rw [hw,hs,Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) hlt

/-- The shift rule and initial-size constraints, independent of the
particular promotion trigger. slot is the first unit position of I. -/
structure Shifted (L : List α) (lab r s slot : α → Nat) : Prop where
  scale : ∀ i ∈ L, ∃ h : Nat, s i = 2^h
  base : ∀ i ∈ L, r i ≤ s i
  offset : ∀ i ∈ L, slot i = start (lab i) (s i) + 2*s i ∨
    (slot i + 2*s i = start (lab i) (s i) ∧ r i < s i)

variable {s slot : α → Nat}

/-- Five possible cells. The two same-scale cases cost 32W and 16W.
In the three smaller cases only the label cell and r < W are needed. -/
theorem cells (assignment : Shifted L lab r s slot)
    {i : α} (hi : i ∈ L) {c k W : Nat} (hw : W = 2^k)
    (lo : c*W ≤ slot i) (up : slot i+s i ≤ c*W+W) :
    (lab i / W = c-2 ∧ r i ≤ W) ∨
    (lab i / W = c+2 ∧ r i < W) ∨
    (lab i / W = c-1 ∧ r i < W) ∨
    (lab i / W = c ∧ r i < W) ∨
    (lab i / W = c+1 ∧ r i < W) := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  have hr := assignment.base i hi
  have hd := assignment.offset i hi
  by_cases he : s i = W
  · rw [he] at hd
    unfold start at hd
    rcases hd with plus | ⟨minus,m⟩
    · have hc : lab i/W + 2 = c := by
        apply Nat.eq_of_mul_eq_mul_right pos
        rw [Nat.add_mul]
        omega
      exact Or.inl ⟨by rw [← hc,Nat.add_sub_cancel],by omega⟩
    · have hc : lab i/W = c + 2 := by
        apply Nat.eq_of_mul_eq_mul_right pos
        rw [Nat.add_mul c]
        omega
      exact Or.inr (Or.inl ⟨hc,m⟩)
  · have lt : s i < W := by omega
    obtain ⟨h,hs⟩ := assignment.scale i hi
    have small := dyadicStep hs hw lt
    have si : 0 < s i := by rw [hs]; exact Nat.pow_pos (by decide)
    have b := bounds (lab i) (s i) si
    have lower : c-1 ≤ lab i/W := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    have upper : lab i/W < c+2 := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.add_mul]
      omega
    right
    right
    omega

/-- The depth clause of Lemma 11, for an arbitrary dyadic node. -/
theorem paletteDepth (init : Initial L R lab n r z y)
    (assignment : Shifted L lab r s slot)
    (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ 2^n)
    {c k W x v : Nat} (hw : W = 2^k) {p : α → Prop}
    (h : ∀ i ∈ L, p i → (R i).atPoint x v ∧ c*W ≤ slot i ∧ slot i+s i ≤ c*W+W) :
    tally p L < 96*W := by
  let full := fun t i => lab i/W = t ∧ (R i).atPoint x v ∧ r i ≤ W
  let thin := fun t i => lab i/W = t ∧ (R i).atPoint x v ∧ r i < W
  have fullCap : ∀ t, tally (full t) L < 32*W :=
    fun t => initialParentDepth init depth (c:=t) (x:=x) (v:=v) hw (fun _ _ h => h)
  have thinCap : ∀ t, tally (thin t) L < 16*W :=
    fun t => initialDepth init depth (c:=t) (x:=x) (v:=v) hw (fun _ _ h => h)
  let a := full (c-2)
  let b := thin (c+2)
  let d := thin (c-1)
  let e := thin c
  let f := thin (c+1)
  have cover : tally p L ≤ tally a L + tally (fun i => b i ∨ d i ∨ e i ∨ f i) L := by
    apply tally_cover
    intro i hi pi
    obtain ⟨pt,lo,up⟩ := h i hi pi
    rcases cells assignment hi hw lo up with ha | hb | hd | he | hf
    · exact .inl ⟨ha.1,pt,ha.2⟩
    · exact .inr (.inl ⟨hb.1,pt,hb.2⟩)
    · exact .inr (.inr (.inl ⟨hd.1,pt,hd.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨he.1,pt,he.2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨hf.1,pt,hf.2⟩)))
  have u : ∀ g l : α → Prop, tally (fun i => g i ∨ l i) L ≤ tally g L + tally l L :=
    fun _ _ => tally_cover (fun _ _ h => h)
  have hb := u b (fun i => d i ∨ e i ∨ f i)
  have hd := u d (fun i => e i ∨ f i)
  have he := u e f
  have h1 : tally a L < 32*W := fullCap _
  have h2 : tally b L < 16*W := thinCap _
  have h3 : tally d L < 16*W := thinCap _
  have h4 : tally e L < 16*W := thinCap _
  have h5 : tally f L < 16*W := thinCap _
  omega


/-- Project the trigger onto its interval containment condition. u is
the left end of the tested cell inside the assigned supporting interval.
The sign-specific offsets are exactly -1 through 4. A matching source
at 4W must itself be promoted. -/
def Supported (L : List α) (lab r s slot : α → Nat) : Prop :=
  ∀ i ∈ L, r i < s i →
    ∃ k ∈ L, (8*s i ≤ s k ∨ (4*s i ≤ s k ∧ r k < s k)) ∧
      ∃ u, slot k ≤ u ∧ u+s i ≤ slot k+s k ∧
        ((slot i = start (lab i) (s i) + 2*s i ∧
          start (lab i) (s i) ≤ u+4*s i ∧ u ≤ start (lab i) (s i)+s i) ∨
         (slot i + 2*s i = start (lab i) (s i) ∧
          start (lab i) (s i) ≤ u+s i ∧ u ≤ start (lab i) (s i)+4*s i))

def Margin (r s slot : α → Nat) (ω : Nat) (i : α) : Prop :=
  1 < s i → s i ≤ slot i ∧ slot i + 2*s i ≤ ω ∧
    (r i < s i → 2*s i ≤ slot i ∧ slot i + 3*s i ≤ ω)

/-- The both-sides margin follows from the passing test and the existence
of a sufficiently large triggering interval. The induction chooses a
largest-scale counterexample, so no extra upper bound on s is needed. -/
theorem margin (ls : Labels L R lab ξ n) (init : Initial L R lab n r z y)
    (assignment : Shifted L lab r s slot) (prom : Supported L lab r s slot)
    {ω : Nat} (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ ω) :
    ∀ i ∈ L, Margin r s slot ω i := by
  intro i hi
  by_cases ok : Margin r s slot ω i
  · exact ok
  have bad : ∃ j ∈ L, ¬Margin r s slot ω j := ⟨i,hi,ok⟩
  obtain ⟨j,hj,nj,mj⟩ := extreme (fun j k => s k ≤ s j)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ a b => Nat.le_trans b a) bad
  apply False.elim
  apply nj
  intro size
  have bj := assignment.base j hj
  by_cases promoted : r j < s j
  · obtain ⟨k,hk,scale,u,lo,up,off⟩ := prom j hj promoted
    have good : Margin r s slot ω k := by
      by_cases good : Margin r s slot ω k
      · exact good
      have := mj k hk good
      omega
    obtain ⟨a,b,d⟩ := good (by omega)
    have left : 8*s j ≤ slot k ∧ slot k+s k+8*s j ≤ ω := by
      rcases scale with large | ⟨mid,pr⟩
      · omega
      · have := d pr
        omega
    omega
  · have eqr : r j = s j := by omega
    have base := initialMargin ls init depth hj (by omega)
    rw [eqr] at base
    have off := assignment.offset j hj
    omega

/-- The containment clause of Lemma 11. All assigned intervals are
inside the ω unit positions of [2,ω+2). -/
theorem palette (ls : Labels L R lab ξ n) (init : Initial L R lab n r z y)
    (assignment : Shifted L lab r s slot) (prom : Supported L lab r s slot)
    {ω : Nat} (depth : ∀ x y', tally (fun i => (R i).atPoint x y') L ≤ ω) :
    ∀ i ∈ L, 2 ≤ slot i ∧ slot i+s i ≤ ω+2 := by
  intro i hi
  by_cases large : 1 < s i
  · have := margin ls init assignment prom depth i hi large
    omega
  · obtain ⟨k,_,he⟩ := init.scale i hi
    have pos : 0 < r i := by rw [he]; exact Nat.pow_pos (by decide)
    have rb := assignment.base i hi
    have one : s i = 1 := by omega
    have off := assignment.offset i hi
    simp only [one,start,Nat.div_one,Nat.mul_one] at off
    have := labelDepth ls depth hi
    omega


/-! ## Interface to the incidence sums for the promotion argument -/

theorem tally_is_count (p : α → Prop) (L : List α) :
    tally p L = Totals.count L p := (Totals.count_eq L p).symm

/-- Selecting the intermediate sources is done by index. Mapping to
rectangles at the end preserves all multiplicities. -/
theorem count_projection {β : Type} (L : List α) (P : α → Prop)
    (F : α → β) (Q : β → Prop) :
    Totals.count ((Totals.select L P).map F) Q = tally (fun i => P i ∧ Q (F i)) L := by
  classical
  rw [Totals.count_eq]
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases pi : P i <;> by_cases qi : Q (F i) <;>
      simp [Totals.select, List.filter_cons, tally,pi,qi] at ih ⊢ <;> exact ih

/-- Specialization to the exact two fiber caps of Section 4.4: one
horizontal coordinate for vertical sources, both coordinates otherwise.
In the vertical case the hypothesis on P asks that its members cross
the target properly. Horizontally even that requirement is unnecessary. -/
theorem promotionCap (ls : Labels L R lab ξ n) (init : Initial L R lab n r z y)
    {T : α} (ht : T ∈ L) {k c j W : Nat} (hk : k ≤ n) (hw : W = 2^k)
    (depth : ∀ x v, tally (fun i => (R i).atPoint x v) L ≤ 2^n)
    {P : α → Prop} (d : Bool)
    (hu : d = true → lab T / W = c+j)
    (h : ∀ i ∈ L, P i → lab i / W = c ∧ r i < W ∧
      (d = true → proper (R i) (R T))) :
    let rs := (Totals.select L P).map R
    if d then ∀ x, Totals.count rs (fun S => S.X x) ≤ 2*(j+1)*W
    else ∀ x v, Totals.count rs (fun S => S.atPoint x v) ≤ 16*W := by
  have pos : 0 < W := by rw [hw]; exact Nat.pow_pos (by decide)
  dsimp only
  cases d
  · intro x v
    rw [count_projection]
    apply Nat.le_of_lt
    apply initialDepth init depth (c:=c) (x:=x) (v:=v) hw
    rintro i hi ⟨pi,pt⟩
    exact ⟨(h i hi pi).1,pt,(h i hi pi).2.1⟩
  · intro x
    rw [count_projection,Nat.mul_assoc]
    apply Nat.le_of_lt
    have u : lab T < (c+j+1)*W :=
      (Nat.div_lt_iff_lt_mul pos).mp (by rw [hu rfl]; omega)
    apply atBound ls ht hk hw u (x:=x)
    rintro i hi ⟨pi,xi⟩
    obtain ⟨ci,_,pr⟩ := h i hi pi
    have lb : c*W ≤ lab i := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq ci.symm)
    have ub : lab i < (c+1)*W := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [Nat.succ_mul] at ub
    exact ⟨⟨⟨lb,ub,(pr rfl).1⟩,(pr rfl).2⟩,xi⟩

end ColoringRectangles.Witness

