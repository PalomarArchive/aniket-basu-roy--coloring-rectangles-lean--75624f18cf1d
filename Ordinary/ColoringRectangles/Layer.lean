module

public import Std

@[expose] public section

/-!
# From horizontal domination to a Grundy coloring of intervals

Coordinates are natural numbers, for example endpoint ranks. Vertices are
indexed, even when their rectangles coincide. Colors start at zero.
The interval Grundy estimate is an explicit input to `layerBound`.
The reduction itself is `layerTransfer`.

Runs merge adjacent occupied integers as well as overlapping intervals.
This is harmless on the integer grid. Each run is an interval of consecutive
integers, hence represents a closed interval with integer endpoints and
the same intersection and depth data.
-/

namespace ColoringRectangles.Layer

structure Rect where
  left : Nat
  right : Nat
  bottom : Nat
  top : Nat
  widthOK : left ≤ right
  heightOK : bottom ≤ top

def Rect.X (r : Rect) (x : Nat) : Prop := r.left ≤ x ∧ x ≤ r.right
def Rect.Y (r : Rect) (y : Nat) : Prop := r.bottom ≤ y ∧ y ≤ r.top
def Rect.atPoint (r : Rect) (x y : Nat) : Prop := r.X x ∧ r.Y y

variable {n : Nat}

/-- At each height of each rectangle, every earlier layer meets its slice. -/
def Dominates (R : Fin n → Rect) (c : Fin n → Nat) : Prop :=
  ∀ i y, (R i).Y y → ∀ k, k < c i →
    ∃ j, c j = k ∧ (R j).Y y ∧ ∃ x, (R i).X x ∧ (R j).X x

/-- Any w+1 indices through one point include a repeated index. -/
def DepthAtMost (R : Fin n → Rect) (w : Nat) : Prop :=
  ∀ x y (f : Fin (w + 1) → Fin n),
    (∀ a, (R (f a)).atPoint x y) → ∃ a b, a ≠ b ∧ f a = f b

def IsInterval (p : Nat → Prop) : Prop :=
  (∃ x, p x) ∧ (∃ b, ∀ x, p x → x ≤ b) ∧
    ∀ a b z, p a → p b → a ≤ z → z ≤ b → p z

/-- Active vertices are selected by A. The others are ignored. -/
def IntervalDepth (A : Fin n → Prop) (I : Fin n → Nat → Prop) (w : Nat) : Prop :=
  ∀ x (f : Fin (w + 1) → Fin n),
    (∀ a, A (f a) ∧ I (f a) x) → ∃ a b, a ≠ b ∧ f a = f b

def Proper (A : Fin n → Prop) (I : Fin n → Nat → Prop) (c : Fin n → Nat) : Prop :=
  ∀ i j, A i → A j → c i = c j → ∀ x, I i x → I j x → i = j

def SeesEarlier (A : Fin n → Prop) (I : Fin n → Nat → Prop) (c : Fin n → Nat) : Prop :=
  ∀ i, A i → ∀ k, k < c i → ∃ j, A j ∧ c j = k ∧ ∃ x, I i x ∧ I j x

/-- A numerical interval result. A target vertex ensures nonemptiness.
The output K is a color count, so each zero-based color is below K. -/
def IntervalBound (w K : Nat) : Prop :=
  ∀ (m : Nat) (A : Fin m → Prop) (I : Fin m → Nat → Prop) (c : Fin m → Nat),
    (∀ i, A i → IsInterval (I i)) → Proper A I c → SeesEarlier A I c →
    IntervalDepth A I w → ∀ i, A i → c i < K

def Between (a b z : Nat) : Prop := (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)

def Run (p : Nat → Prop) (a b : Nat) : Prop :=
  ∀ z, Between a b z → p z

private theorem runReverse {p : Nat → Prop} {a b : Nat}
    (h : Run p a b) : Run p b a := by
  intro z hz
  exact h z (Or.symm hz)

private theorem runJoin {p : Nat → Prop} {a b c : Nat}
    (h : Run p a b) (g : Run p b c) : Run p a c := by
  intro z hz
  by_cases ha : Between a b z
  · exact h z ha
  · apply g
    unfold Between at hz ha ⊢
    omega

private theorem runContains {p : Nat → Prop} {a b : Nat}
    (h : Run p a b) : p b := by
  apply h
  unfold Between
  omega

private theorem runConvex {p : Nat → Prop} {s a b z : Nat}
    (ha : Run p s a) (hb : Run p s b) (haz : a ≤ z) (hzb : z ≤ b) :
    Run p s z := by
  intro u hu
  by_cases h : Between s a u
  · exact ha u h
  · apply hb
    unfold Between at hu h ⊢
    omega

private theorem leastBy (f : Fin n → Nat) (p : Fin n → Prop) (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → f i ≤ f j := by
  have aux : ∀ b : Nat, (∃ i, p i ∧ f i ≤ b) →
      ∃ i, p i ∧ ∀ j, p j → f i ≤ f j := by
    intro b
    induction b with
    | zero =>
      intro he
      obtain ⟨i, hi, hle⟩ := he
      refine ⟨i, hi, ?_⟩
      intro j _
      omega
    | succ b ih =>
      intro he
      by_cases hlow : ∃ i, p i ∧ f i ≤ b
      · exact ih hlow
      · obtain ⟨i, hi, hle⟩ := he
        refine ⟨i, hi, ?_⟩
        intro j hj
        have hgt : ¬ f j ≤ b := fun hle' => hlow ⟨j, hj, hle'⟩
        omega
  obtain ⟨i, hi⟩ := h
  exact aux (f i) ⟨i, hi, Nat.le_refl _⟩

variable (R : Fin n → Rect) (c : Fin n → Nat) (y : Nat)

/-- The discrete union of a layer's projections at a single height. -/
def Covered (k x : Nat) : Prop :=
  ∃ i, (R i).Y y ∧ c i = k ∧ (R i).X x

/-- The component containing the left endpoint of rectangle i. -/
def Merged (i : Fin n) (x : Nat) : Prop :=
  Run (Covered R c y (c i)) (R i).left x

/-- Keep only the least index in each component, separately for each color. -/
def Active (i : Fin n) : Prop :=
  (R i).Y y ∧ ∀ j, (R j).Y y → c j = c i →
    Merged R c y i (R j).left → i.val ≤ j.val

theorem originalIncluded {i : Fin n} {x : Nat} (hy : (R i).Y y) (hx : (R i).X x) :
    Merged R c y i x := by
  intro z hz
  refine ⟨i, hy, rfl, ?_⟩
  unfold Between at hz
  unfold Rect.X at hx ⊢
  omega

theorem activeAt {k x : Nat} (h : Covered R c y k x) :
    ∃ i, Active R c y i ∧ c i = k ∧ Merged R c y i x := by
  let p := fun i => (R i).Y y ∧ c i = k ∧ Merged R c y i x
  have he : ∃ i, p i := by
    obtain ⟨i, hi, heq, hx⟩ := h
    exact ⟨i, hi, heq, originalIncluded R c y hi hx⟩
  obtain ⟨i, hi, hmin⟩ := leastBy Fin.val p he
  obtain ⟨hiy, hik, hix⟩ := hi
  refine ⟨i, ⟨hiy, ?_⟩, hik, hix⟩
  intro j hj hji hrun
  apply hmin
  refine ⟨hj, hji.trans hik, ?_⟩
  unfold Merged
  rw [hji]
  exact runJoin (runReverse hrun) hix

theorem mergedIntervals {B : Nat} (hB : ∀ i, (R i).right ≤ B) :
    ∀ i, Active R c y i → IsInterval (Merged R c y i) := by
  intro i hi
  refine ⟨⟨(R i).left, originalIncluded R c y hi.1 ⟨Nat.le_refl _, (R i).widthOK⟩⟩,
    ⟨B, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j, _, _, hj⟩ := runContains hx
    exact Nat.le_trans hj.2 (hB j)
  · intro a b z ha hb haz hzb
    exact runConvex ha hb haz hzb

theorem mergedProper : Proper (Active R c y) (Merged R c y) c := by
  intro i j hi hj hc x hix hjx
  have hji : Merged R c y i (R j).left := by
    unfold Merged at hjx
    rw [← hc] at hjx
    exact runJoin hix (runReverse hjx)
  have hij : Merged R c y j (R i).left := by
    unfold Merged at hix
    rw [hc] at hix
    exact runJoin hjx (runReverse hix)
  apply Fin.ext
  exact Nat.le_antisymm (hi.2 j hj.1 hc.symm hji) (hj.2 i hi.1 hc hij)

theorem mergedSeesEarlier (h : Dominates R c) :
    SeesEarlier (Active R c y) (Merged R c y) c := by
  intro i hi k hk
  obtain ⟨j, hj, hjy, x, hix, hjx⟩ := h i y hi.1 k hk
  obtain ⟨a, ha, hak, hax⟩ := activeAt R c y (k := k) (x := x) ⟨j, hjy, hj, hjx⟩
  exact ⟨a, ha, hak, x, originalIncluded R c y hi.1 hix, hax⟩

theorem mergedDepth {w : Nat} (hw : DepthAtMost R w) :
    IntervalDepth (Active R c y) (Merged R c y) w := by
  intro x f hf
  have hcover : ∀ a, Covered R c y (c (f a)) x := by
    intro a
    exact runContains (hf a).2
  let g := fun a => Classical.choose (hcover a)
  have hg : ∀ a, (R (g a)).Y y ∧ c (g a) = c (f a) ∧ (R (g a)).X x :=
    fun a => Classical.choose_spec (hcover a)
  obtain ⟨a, b, hab, he⟩ := hw x y g (fun a => ⟨(hg a).2.2, (hg a).1⟩)
  have hcol : c (f a) = c (f b) :=
    (hg a).2.1.symm.trans ((congrArg c he).trans (hg b).2.1)
  exact ⟨a, b, hab, mergedProper R c y _ _ (hf a).1 (hf b).1 hcol x (hf a).2 (hf b).2⟩

private theorem bounded {m : Nat} (f : Fin m → Nat) : ∃ b, ∀ i, f i ≤ b := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih (fun j => f j.succ)
    refine ⟨b + f 0, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j =>
      have hj : f j.succ ≤ b := hb j
      omega

/-- Every input rectangle can serve as the target. Its layer number occurs
in an interval Grundy coloring of no greater depth. -/
theorem layerTransfer {w : Nat}
    (hd : Dominates R c) (hw : DepthAtMost R w) (target : Fin n) :
    ∃ (A : Fin n → Prop) (I : Fin n → Nat → Prop),
      (∀ i, A i → IsInterval (I i)) ∧ Proper A I c ∧ SeesEarlier A I c ∧
      IntervalDepth A I w ∧ ∃ i, A i ∧ c i = c target := by
  let z := (R target).bottom
  have hy : (R target).Y z := ⟨Nat.le_refl _, (R target).heightOK⟩
  obtain ⟨B, hB⟩ := bounded (fun i => (R i).right)
  obtain ⟨i, hi, hic, _⟩ := activeAt R c z (k := c target) (x := (R target).left)
    ⟨target, hy, rfl, Nat.le_refl _, (R target).widthOK⟩
  exact ⟨Active R c z, Merged R c z, mergedIntervals R c z hB, mergedProper R c z,
    mergedSeesEarlier R c z hd, mergedDepth R c z hw, i, hi, hic⟩

/-- A transfer theorem uniform in the externally supplied interval bound. -/
theorem layerBound {w K : Nat}
    (hd : Dominates R c) (hw : DepthAtMost R w) (hFF : IntervalBound w K) :
    ∀ i, c i < K := by
  intro target
  obtain ⟨A, I, hi, hp, hs, hdepth, j, hj, hjc⟩ := layerTransfer R c hd hw target
  rw [← hjc]
  exact hFF n A I c hi hp hs hdepth j hj

/-- If R has the smaller right endpoint and S is not vertically contained
in R, then S contains one of the two right corners of R. -/
theorem rightCorner (r s : Rect) (hr : r.right ≤ s.right)
    (hx : ∃ x, r.X x ∧ s.X x) (hy : ∃ y, r.Y y ∧ s.Y y)
    (hn : ¬ (r.bottom ≤ s.bottom ∧ s.top ≤ r.top)) :
    s.atPoint r.right r.bottom ∨ s.atPoint r.right r.top := by
  obtain ⟨x, hx1, hx2⟩ := hx
  obtain ⟨u, hy1, hy2⟩ := hy
  unfold Rect.X at hx1 hx2
  unfold Rect.Y at hy1 hy2
  unfold Rect.atPoint Rect.X Rect.Y
  omega


/-- Combine q colors within each layer with an interval bound of K.
The conclusion is an actual coloring by residues in [0, K*q). -/
theorem layerColoring {w K q : Nat}
    (hd : Dominates R c) (hw : DepthAtMost R w) (hFF : IntervalBound w K)
    (localColor : Fin n → Fin q)
    (hloc : ∀ i j x z, (R i).atPoint x z → (R j).atPoint x z →
      c i = c j → localColor i = localColor j → i = j) :
    ∃ col : Fin n → Fin (K * q), ∀ i j x z,
      (R i).atPoint x z → (R j).atPoint x z → col i = col j → i = j := by
  have upper : ∀ i k, c i < k → c i * q + (localColor i).val < k * q := by
    intro i k hk
    have h := Nat.mul_le_mul_right q (show Nat.succ (c i) ≤ k from hk)
    rw [Nat.succ_mul] at h
    omega
  let col := fun i => (⟨c i * q + (localColor i).val,
    upper i K (layerBound R c hd hw hFF i)⟩ : Fin (K * q))
  refine ⟨col, ?_⟩
  intro i j x z hi hj he
  have hcode : c i * q + (localColor i).val = c j * q + (localColor j).val :=
    congrArg Fin.val he
  have hc : c i = c j := by
    have h1 := upper i (c j)
    have h2 := upper j (c i)
    omega
  apply hloc i j x z hi hj hc
  apply Fin.ext
  rw [hc] at hcode
  omega

/-! A mark-geometry result independent of the interval estimate.
Weights can be integer multiplicities after clearing denominators.
The list may contain repetitions. -/

noncomputable def mass (a : Fin n → Nat) (p : Fin n → Prop) (l : List (Fin n)) : Nat := by
  classical
  exact (l.map (fun i => if p i then a i else 0)).sum

private theorem massCons (a : Fin n → Nat) (p : Fin n → Prop) (i : Fin n)
    (l : List (Fin n)) [Decidable (p i)] :
    mass a p (i :: l) = (if p i then a i else 0) + mass a p l := by
  by_cases h : p i <;> simp [mass, h]

private theorem massMono {a : Fin n → Nat} {p q : Fin n → Prop} {l : List (Fin n)}
    (h : ∀ i ∈ l, p i → q i) : mass a p l ≤ mass a q l := by
  classical
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := h i (List.mem_cons_self)
    rw [massCons, massCons]
    by_cases hp : p i
    · simp [hp, hi hp, ht]
    · simp [hp]
      omega

private theorem massZero {a : Fin n → Nat} {p : Fin n → Prop} {l : List (Fin n)}
    (h : ¬ ∃ i ∈ l, p i) : mass a p l = 0 := by
  classical
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    have hi : ¬ p i := fun hpi => h ⟨i, List.mem_cons_self, hpi⟩
    have hl : ¬ ∃ j ∈ l, p j := by
      rintro ⟨j, hj, hp⟩
      exact h ⟨j, List.mem_cons_of_mem i hj, hp⟩
    rw [massCons, ih hl, if_neg hi]

private theorem massSplit (a : Fin n → Nat) (p q : Fin n → Prop) (l : List (Fin n)) :
    mass a p l = mass a (fun i => p i ∧ q i) l +
      mass a (fun i => p i ∧ ¬ q i) l := by
  classical
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    rw [massCons, massCons, massCons, ih]
    by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq] <;> omega

/-- A rectangle indexed by j meets the marked horizontal slice of i. -/
def MeetsMark (m : Fin n → Nat) (i j : Fin n) : Prop :=
  (R j).Y (m i) ∧ ∃ x, (R i).X x ∧ (R j).X x

private theorem oneSide (a m : Fin n → Nat) (l : List (Fin n)) (D x : Nat)
    (valid : ∀ i ∈ l, (R i).Y (m i))
    (budget : ∀ i ∈ l, mass a (MeetsMark R m i) l ≤ D)
    (q : Fin n → Prop)
    (side : ∀ i j, q i → q j →
      (m i ≤ y ∧ m j ≤ y) ∨ (y ≤ m i ∧ y ≤ m j)) :
    mass a (fun i => (R i).atPoint x y ∧ q i) l ≤ D := by
  let p := fun i => i ∈ l ∧ (R i).atPoint x y ∧ q i
  by_cases h : ∃ i, p i
  · let dist := fun i => (m i - y) + (y - m i)
    obtain ⟨i, hi, hmin⟩ := leastBy dist p h
    obtain ⟨hil, ⟨hix, _⟩, hqi⟩ := hi
    apply Nat.le_trans _ (budget i hil)
    apply massMono
    intro j hjl hj
    obtain ⟨⟨hjx, hjy⟩, hqj⟩ := hj
    have hdist : dist i ≤ dist j := hmin j ⟨hjl, ⟨hjx, hjy⟩, hqj⟩
    have hside := side i j hqi hqj
    have hmj := valid j hjl
    refine ⟨?_, x, hix, hjx⟩
    unfold Rect.Y at hjy hmj ⊢
    dsimp [dist] at hdist
    omega
  · have he : ¬ ∃ i ∈ l, (R i).atPoint x y ∧ q i := h
    rw [massZero he]
    exact Nat.zero_le _

/-- If the mass touching every mark of the support is at most D,
the total mass through any point is at most 2D. -/
theorem weightedMarkDepth (a m : Fin n → Nat) (l : List (Fin n)) (D : Nat)
    (valid : ∀ i ∈ l, (R i).Y (m i))
    (budget : ∀ i ∈ l, mass a (MeetsMark R m i) l ≤ D) :
    ∀ x z, mass a (fun i => (R i).atPoint x z) l ≤ 2 * D := by
  intro x z
  rw [massSplit a _ (fun i => m i ≤ z)]
  have lo := oneSide R z a m l D x valid budget (fun i => m i ≤ z)
    (fun _ _ hi hj => Or.inl ⟨hi, hj⟩)
  have up := oneSide R z a m l D x valid budget (fun i => ¬ m i ≤ z)
    (fun _ _ hi hj => Or.inr ⟨Nat.le_of_not_ge hi, Nat.le_of_not_ge hj⟩)
  rw [Nat.two_mul]
  exact Nat.add_le_add lo up


/-! ## Polychromatic labeling for interval queries

After sorting the copies by nondecreasing left endpoints, assign each new
copy to a label whose maximum right endpoint so far is smallest. An unused
label has priority over every used label. For every right-end threshold,
while any label is absent among the qualifying copies, all their labels
are distinct. This invariant avoids choices about ties among endpoints.
-/

open Classical in
noncomputable def tally (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => tally p n + (if p n then 1 else 0)

private theorem tallyCongr (p q : Nat → Prop) (m : Nat)
    (h : ∀ i, i < m → (p i ↔ q i)) : tally p m = tally q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' := ih (fun i hi => h i (by omega))
    by_cases hpm : p m
    · have hqm := (h m (by omega)).mp hpm
      simp [tally, h', hpm, hqm]
    · have hqm : ¬ q m := fun h' => hpm ((h m (by omega)).mpr h')
      simp [tally, h', hpm, hqm]

private theorem tallyBound (p : Nat → Prop) (m : Nat) :
    tally p m ≤ m ∧ ∀ k, k < m → ¬ p k → tally p m < m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    obtain ⟨hb, hh⟩ := ih
    rw [tally]
    constructor
    · split <;> omega
    · intro k hk hp
      by_cases hkm : k = m
      · subst k
        rw [if_neg hp]
        omega
      · have ht := hh k (by omega) hp
        split <;> omega

private theorem tallyAdd (p q : Nat → Prop) (m j : Nat) (hj : j < m)
    (hp : ¬ p j) (h : ∀ k, q k ↔ p k ∨ j = k) :
    tally q m = tally p m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tally, tally]
    by_cases hm : j = m
    · subst j
      have he := tallyCongr q p m (by
        intro i hi
        rw [h, or_iff_left (show m ≠ i by omega)])
      have ht := (h m).mpr (Or.inr rfl)
      simp [he, ht, hp]
    · have he := ih (by omega)
      have ht : q m ↔ p m := (h m).trans (or_iff_left hm)
      by_cases hpm : p m
      · simp [he, hpm, ht.mpr hpm]
      · have hqm : ¬ q m := fun hq => hpm (ht.mp hq)
        simp [he, hpm, hqm]

/-- Right endpoint threshold a has been reached by label k in [0,p). -/
def Seen (r c : Nat → Nat) (p a k : Nat) : Prop :=
  ∃ i, i < p ∧ c i = k ∧ a ≤ r i

private def front (r c : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => if c p = k then max (r p + 1) (front r c k p) else front r c k p

private theorem seenNext (r c : Nat → Nat) (p a k : Nat) :
    Seen r c (p+1) a k ↔ Seen r c p a k ∨ (c p = k ∧ a ≤ r p) := by
  constructor
  · rintro ⟨i, hi, hc, hr⟩
    by_cases he : i = p
    · subst i
      exact Or.inr ⟨hc,hr⟩
    · exact Or.inl ⟨i, by omega, hc, hr⟩
  · rintro (⟨i,hi,hc,hr⟩|⟨hc,hr⟩)
    · exact ⟨i, by omega, hc, hr⟩
    · exact ⟨p, by omega, hc, hr⟩

private theorem seenFront (r c : Nat → Nat) (p a k : Nat) :
    Seen r c p a k ↔ a < front r c k p := by
  induction p with
  | zero => simp [Seen, front]
  | succ p ih =>
    rw [seenNext, ih, front]
    by_cases he : c p = k
    · rw [if_pos he, Nat.max_def]
      split <;> omega
    · simp [he]

private def Good (r c : Nat → Nat) (m p : Nat) : Prop :=
  ∀ a k, k < m → ¬ Seen r c p a k →
    tally (fun i => a ≤ r i) p = tally (Seen r c p a) m

private theorem goodStep (r c : Nat → Nat) (m p : Nat)
    (h : Good r c m p) (hm : c p < m)
    (hmin : ∀ k, k < m → front r c (c p) p ≤ front r c k p) :
    Good r c m (p+1) := by
  intro a k hk hmiss
  have hprev : ¬ Seen r c p a k :=
    fun hs => hmiss ((seenNext r c p a k).mpr (Or.inl hs))
  have hlow : ¬ Seen r c p a (c p) := by
    rw [seenFront] at hprev ⊢
    have ht := hmin k hk
    omega
  have he := h a k hk hprev
  rw [tally, he]
  by_cases qualifies : a ≤ r p
  · rw [if_pos qualifies]
    symm
    apply tallyAdd _ _ m (c p) hm hlow
    intro j
    simp [seenNext, qualifies]
  · rw [if_neg qualifies, Nat.add_zero]
    apply tallyCongr
    intro j _
    simp [seenNext, qualifies]

private theorem seenSame (r c d : Nat → Nat) (p a : Nat)
    (h : ∀ i, i < p → c i = d i) :
    Seen r c p a = Seen r d p a := by
  funext k
  apply propext
  constructor
  · rintro ⟨i, hi, hc, hr⟩
    exact ⟨i, hi, (h i hi).symm.trans hc, hr⟩
  · rintro ⟨i, hi, hd, hr⟩
    exact ⟨i, hi, (h i hi).trans hd, hr⟩

private theorem frontSame (r c d : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → c i = d i) :
    ∀ k, front r c k n = front r d k n := by
  intro k
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [front, front, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem labelPrefixes (r : Nat → Nat) (m n : Nat) (hm : 0 < m) :
    ∃ c : Nat → Nat, (∀ i, i < n → c i < m) ∧ ∀ p, p ≤ n → Good r c m p := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => hm, ?_⟩
    intro p hp a k hk _
    have he : p = 0 := by omega
    subst p
    have hz : ∀ t, tally (Seen r (fun _ => 0) 0 a) t = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [tally, ih]
        simp [Seen]
    exact (hz m).symm
  | succ n ih =>
    obtain ⟨c, hc, hgood⟩ := ih
    obtain ⟨j, _, hmin⟩ := leastBy (fun i : Fin m => front r c i.val n)
      (fun _ => True) ⟨⟨0, hm⟩, trivial⟩
    let d := fun i => if i = n then j.val else c i
    have hdn : d n = j.val := by simp [d]
    have hsame : ∀ i, i < n → c i = d i := by
      intro i hi
      simp [d, show i ≠ n by omega]
    have ho : ∀ p, p ≤ n → Good r d m p := by
      intro p hp a
      rw [← seenSame r c d p a (fun i hi => hsame i (by omega))]
      exact hgood p hp a
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · subst i
        rw [hdn]
        exact j.isLt
      · rw [← hsame i (by omega)]
        exact hc i (by omega)
    · intro p hp
      by_cases he : p = n+1
      · subst p
        apply goodStep r d m n (ho n (by omega)) (by rw [hdn]; exact j.isLt)
        intro k hk
        rw [hdn, ← frontSame r c d n hsame, ← frontSame r c d n hsame]
        exact hmin ⟨k, hk⟩ trivial
      · exact ho p (by omega)

private theorem leftPrefix (l : Nat → Nat) (n b : Nat)
    (sorted : ∀ i j, i ≤ j → j < n → l i ≤ l j) :
    ∃ p, p ≤ n ∧ ∀ i, i < n → (l i ≤ b ↔ i < p) := by
  induction n with
  | zero => exact ⟨0, by omega, by intro i hi; omega⟩
  | succ n ih =>
    by_cases h : l n ≤ b
    · refine ⟨n+1, by omega, ?_⟩
      intro i hi
      have h' := sorted i n (by omega) (by omega)
      omega
    · obtain ⟨p, hp, hg⟩ := ih (fun i j hij hj => sorted i j hij (by omega))
      refine ⟨p, by omega, ?_⟩
      intro i hi
      by_cases he : i = n
      · subst i
        omega
      · exact hg i (by omega)

private theorem tallyCut (s : Nat → Prop) (n p : Nat) (hp : p ≤ n) :
    tally (fun i => i < p ∧ s i) n = tally s p := by
  induction n with
  | zero =>
    have h : p = 0 := by omega
    subst p
    rfl
  | succ n ih =>
    by_cases he : p = n+1
    · subst p
      apply tallyCongr
      intro i hi
      exact and_iff_right hi
    · rw [tally, if_neg (by intro h; omega), Nat.add_zero, ih (by omega)]

/-- Give labels in [0,m) to the first n intervals, sorted by left endpoint.
Every query [a,b] meeting at least m copies sees every label. The two overlap
inequalities express intersection of closed intervals. -/
theorem queryLabels (l r : Nat → Nat) (m n : Nat) (hm : 0 < m)
    (sorted : ∀ i j, i ≤ j → j < n → l i ≤ l j) :
    ∃ c : Nat → Nat, (∀ i, i < n → c i < m) ∧
      ∀ a b, m ≤ tally (fun i => l i ≤ b ∧ a ≤ r i) n →
      ∀ k, k < m → ∃ i, i < n ∧ c i = k ∧ l i ≤ b ∧ a ≤ r i := by
  obtain ⟨lab, hl, hg⟩ := labelPrefixes r m n hm
  refine ⟨lab, hl, ?_⟩
  intro a b hcount k hk
  obtain ⟨p,hp,hpref⟩ := leftPrefix l n b sorted
  have hcut : tally (fun i => l i ≤ b ∧ a ≤ r i) n =
      tally (fun i => a ≤ r i) p := by
    rw [← tallyCut (fun i => a ≤ r i) n p hp]
    apply tallyCongr
    intro i hi
    rw [hpref i hi]
  rw [hcut] at hcount
  have hseen : Seen r lab p a k := by
    apply Classical.byContradiction
    intro hmiss
    have hlt := (tallyBound (Seen r lab p a) m).2 k hk hmiss
    rw [hg p hp a k hk hmiss] at hcount
    omega
  obtain ⟨i, hi, he, hr⟩ := hseen
  exact ⟨i, by omega, he, (hpref i (by omega)).mpr hi, hr⟩

end ColoringRectangles.Layer
