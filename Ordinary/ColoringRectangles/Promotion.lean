module

public import ColoringRectangles.Geometry
public import ColoringRectangles.Totals
public import ColoringRectangles.Window

@[expose] public section

/-!
# The supporting-unit argument in Section 4.4

A source position in a list has two distinct endpoint tokens. The position
can recur in many intermediate rectangles' tests. Its token counts only
once in the upper bound at the target. The relative size classes are the
ones eligible for a promotion at W.
-/
namespace ColoringRectangles.Promotion
open Layer Geometry Charge Window Totals
open Classical
noncomputable section

inductive Size where
  | four   -- matching at 4W
  | eight  -- nonmatching at 8W
  | large (n : Nat)  -- matching at 8W or eligible at 16W and above

def Size.ratio : Size → Nat
  | .four => 4
  | .eight => 8
  | .large n => 8*(n+1)

structure Source where
  rect : Rect
  base : Bool
  mark : Nat
  size : Size
  slot : Int
  sign : Bool

/-- The list of potential supporters is restricted to the three classes
for a fixed direction. The large class is allowed to over-include sizes,
provided the coarser failed test counts them. -/
def Source.matches (s : Source) (d : Bool) : Prop := s.base = false ∧ s.sign = d
def Source.valid (s : Source) (d : Bool) (T : Rect) : Prop :=
  RankedPair s.rect T ∧ (s.base = true → s.sign = true) ∧
  (s.size = .four → s.matches d) ∧ (s.size = .eight → ¬s.matches d) ∧
  (s.size = .large 0 → s.matches d)

abbrev Token := Source × Bool
def tokens (U : List Source) := U.flatMap fun s => [(s,false),(s,true)]
def live (T : Rect) (d : Bool) (a : Token) :=
  Retained d a.1.rect T a.1.base a.1.mark a.2
def test (T : Rect) (t : Int) (d : Bool) (j : Nat) (a : Token) :=
  live T d a ∧ a.1.slot ∈ bins t d j a.1.size.ratio
def coarse (T : Rect) (t : Int) (d : Bool) (a : Token) :=
  live T d a ∧ ∃ n, a.1.size = .large n ∧ a.1.slot ∈ bins (t/2) d 0 (4*(n+1))
def part (T : Rect) (d : Bool) (sz : Size) (p : Source → Prop) (a : Token) :=
  live T d a ∧ a.1.size = sz ∧ p a.1
def slice (k : Int) (s : Source) := s.slot = k
def group (ks : List Int) (s : Source) := s.slot ∈ ks

def FiberCap (rs : List Rect) (d : Bool) (W j : Nat) : Prop :=
  if d then ∀ x, count rs (fun R => R.X x) ≤ 2*(j+1)*W
  else ∀ x y, count rs (fun R => R.atPoint x y) ≤ 16*W

variable {W j : Nat} {T : Rect} {t : Int} {d b : Bool} {rs : List Rect} {U : List Source}

theorem transferred {a : Token} {R : Rect} (hr : Cross d R T) (ha : test R t d j a) :
    test T t d j a := ⟨retainedTransfer ha.1 hr,ha.2⟩

theorem fiber (hc : ∀ R ∈ rs, Cross d R T) (hf : FiberCap rs d W j)
    (t : Int) (a : Token) :
    count rs (fun R => test R t d j a) ≤ ind (test T t d j a) * (g d j * W) := by
  by_cases hn : test T t d j a
  · rw [pos hn, Nat.one_mul]
    cases d
    · refine Nat.le_trans (count_mono ?_) (hf T.left (Endpoint false a.1.rect a.2))
      exact fun R hR h => horizontalFiber h.1 (hc R hR) ⟨Nat.le_refl _, T.widthOK⟩
    · refine Nat.le_trans (count_mono ?_) (hf (Endpoint true a.1.rect a.2))
      exact fun _ _ h => verticalFiber h.1
  · rw [neg hn,Nat.zero_mul]
    calc
      _ ≤ total rs (fun _ => 0) := total_mono (fun R hR => by
        rw [neg (fun (h : test R t d j a) => hn (transferred (hc R hR) h))]; exact Nat.le_refl _)
      _ = 0 := by rw [total_const,Nat.mul_zero]

/-- Equation (5) before dividing by the promotion threshold. -/
theorem doubleCount (hw : 0 < W) (hc : ∀ R ∈ rs, Cross d R T)
    (hf : FiberCap rs d W j)
    (hp : ∀ R ∈ rs, theta d * W ≤ count (tokens U) (test R t d j)) :
    theta d * rs.length ≤ g d j * count (tokens U) (test T t d j) := by
  have h : rs.length*(theta d*W) ≤ g d j * W * count (tokens U) (test T t d j) := by
    rw [← total_const]
    refine Nat.le_trans (total_mono hp) ?_
    unfold count
    rw [swap rs (tokens U) (fun R a => ind (test R t d j a)), ← total_mul]
    apply total_mono
    intro a _
    rw [Nat.mul_comm (g d j * W)]
    exact fiber hc hf t a
  apply Nat.le_of_mul_le_mul_right _ hw
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : theta d*rs.length*W = rs.length*(theta d*W)))
    (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

def initial (b : Bool) (eight : List Int) : Nat :=
  if b then (if eight.isEmpty then 1 else 3) else 2

def remainderCost (T : Rect) (d : Bool) (U : List Source) (four eight : List Int) :=
  count (tokens U) (part T d .eight (group eight)) +
  total four (fun k => count (tokens U) (part T d .four (slice k)))

/-- Each supporting token is accounted for by a failed test or a small
exceptional slot. Large sources need not be charged separately if E8 is empty. -/
theorem classify {a : Token} (hj : j ≤ 4) (h : test T t d j a) (b : Bool) :
    (b = true ∧ test T t d 0 a) ∨
    ((b = false ∨ remaining t d j 8 b ≠ []) ∧ coarse T t d a) ∨
    part T d .eight (group (remaining t d j 8 b)) a ∨
    (∃ k ∈ remaining t d j 4 b, part T d .four (slice k) a) := by
  by_cases small : b = true ∧ test T t d 0 a
  · exact Or.inl small
  right
  have out : b = true → a.1.slot ∉ bins t d 0 a.1.size.ratio :=
    fun hb h' => small ⟨hb,h.1,h'⟩
  have hit := h.2
  cases e : a.1.size with
  | four =>
    rw [e] at hit out
    exact .inr (.inr ⟨_,inRem.mpr ⟨hit,out⟩,h.1,e,rfl⟩)
  | eight =>
    rw [e] at hit out
    exact .inr (.inl ⟨h.1,e,inRem.mpr ⟨hit,out⟩⟩)
  | large n =>
    rw [e] at hit out
    left
    refine ⟨?_,h.1,n,e,?_⟩
    · cases b with
      | false => exact .inl rfl
      | true =>
        obtain ⟨x,hx⟩ := liftEight (r:=n+1) (by omega) hit (out rfl)
        exact .inr (by intro he; rw [he] at hx; contradiction)
    · apply parent (by omega) hj
      rw [← Nat.mul_assoc]
      exact hit

theorem partition (hj : j ≤ 4)
    (hs : b = true → count (tokens U) (test T t d 0) ≤ theta d * W)
    (hc : count (tokens U) (coarse T t d) ≤ 2 * (theta d * W)) :
    count (tokens U) (test T t d j) ≤
    initial b (remaining t d j 8 b) * (theta d * W) +
    remainderCost T d U (remaining t d j 4 b) (remaining t d j 8 b) := by
  let F := remaining t d j 4 b
  let E := remaining t d j 8 b
  let A (a : Token) := b = true ∧ test T t d 0 a
  let B (a : Token) := (b = false ∨ E ≠ []) ∧ coarse T t d a
  have hab : count (tokens U) A + count (tokens U) B ≤ initial b E * (theta d * W) := by
    have bb : count (tokens U) B ≤ 2*(theta d*W) :=
      Nat.le_trans (count_mono (fun _ _ h => h.2)) hc
    by_cases hb : b = true
    · have aa : count (tokens U) A ≤ theta d*W :=
        Nat.le_trans (count_mono (fun _ _ h => h.2)) (hs hb)
      by_cases he : E = []
      · have bz : count (tokens U) B = 0 := by
          simp [count,B,hb,he,ind,total_const]
        rw [bz,he,hb]; simpa [initial] using aa
      · have hh : E.isEmpty = false := by
          cases hcases : E
          · exact False.elim (he hcases)
          · rfl
        rw [show initial b E = 3 by simp [initial,hb,hh]]
        omega
    · have az : count (tokens U) A = 0 := by simp [count,A,hb,ind,total_const]
      rw [az,Nat.zero_add,show initial b E = 2 by simp [initial,hb]]
      exact bb
  refine Nat.le_trans ?_ (Nat.add_le_add_right hab (remainderCost T d U F E))
  unfold remainderCost count
  rw [swap F (tokens U) (fun k a => ind (part T d .four (slice k) a)),
      ← total_add, ← total_add, ← total_add]
  apply total_mono
  intro a _
  by_cases h : test T t d j a
  · rw [pos h]
    rcases classify hj h b with ha | hb | h8 | ⟨k,hk,h4⟩
    · rw [pos (show A a from ha)]; omega
    · rw [pos (show B a from hb)]; omega
    · rw [pos (show part T d .eight (group E) a from h8)]; omega
    · have hh := atMost (show k ∈ F from hk) (fun k => ind (part T d .four (slice k) a))
      rw [pos h4] at hh
      omega
  · rw [neg h]; exact Nat.zero_le _

def properHit (T : Rect) (d : Bool) (sz : Size) (p : Source → Prop) (s : Source) :=
  s.size = sz ∧ p s ∧ Cross d s.rect T ∧ ¬ Omitted d T s.base s.mark

def diagonal (T : Rect) (sz : Size) (p : Source → Prop) (e : Bool) (s : Source) :=
  s.size = sz ∧ p s ∧ Corner T s.rect e e

/-- For a proper crossing count both endpoints. For a one-endpoint
arrow charge one of two fixed diagonal corners of the target. -/
theorem tokenBound (sz : Size) (p : Source → Prop)
    (hv : ∀ s ∈ U, s.valid d T) :
    count (tokens U) (part T d sz p) ≤
    count U (diagonal T sz p false) + count U (diagonal T sz p true) +
    2 * count U (properHit T d sz p) := by
  induction U with
  | nil => simp [count,tokens]
  | cons s us ih =>
    have hs := (hv s (by simp)).1
    have htail := ih (fun x h => hv x (by simp [h]))
    have localBound :
        ind (part T d sz p (s,false)) + ind (part T d sz p (s,true)) ≤
        ind (diagonal T sz p false s) + ind (diagonal T sz p true s) +
        2 * ind (properHit T d sz p s) := by
      by_cases both : properHit T d sz p s
      · have f := ind_le (part T d sz p (s,false))
        have h := ind_le (part T d sz p (s,true))
        rw [pos both]; omega
      have one : ∀ e, part T d sz p (s,e) →
          ind (diagonal T sz p false s) + ind (diagonal T sz p true s) ≥ 1 ∧
          ¬ part T d sz p (s,!e) := by
        rintro e ⟨⟨hu,ho⟩,hz,hp⟩
        have nc : ¬ Cross d s.rect T := fun cx => both ⟨hz,hp,cx,ho⟩
        constructor
        · rcases nonproperDiagonal ⟨e,hu⟩ nc with h | h
          · rw [pos (show diagonal T sz p false s from ⟨hz,hp,h⟩)]; omega
          · rw [pos (show diagonal T sz p true s from ⟨hz,hp,h⟩)]; omega
        · intro bad
          have := nonproperUnique hs nc hu bad.1.1
          cases e <;> contradiction
      by_cases hf : part T d sz p (s,false)
      · obtain ⟨h,hn⟩ := one false hf
        rw [pos hf, neg (show ¬part T d sz p (s,true) from hn)]; omega
      rw [neg hf]
      by_cases ht : part T d sz p (s,true)
      · have := (one true ht).1
        rw [pos ht]; omega
      rw [neg ht]; omega
    change count ((s,false)::(s,true)::tokens us) _ ≤ _
    simp only [count,cons] at htail ⊢
    omega

def children (T : Rect) (d : Bool) (U : List Source) (k : Int) :=
  (select U (properHit T d .four (slice k))).map Source.rect

theorem fourBound (k : Int) (hv : ∀ s ∈ U, s.valid d T)
    (h : ∀ e, count U (diagonal T .four (slice k) e) ≤ 16*(4*W)) :
    count (tokens U) (part T d .four (slice k)) ≤
      32*(4*W) + 2*(children T d U k).length := by
  have h' := tokenBound .four (slice k) hv
  unfold children
  rw [List.length_map, ← count_eq]
  have := h false
  have := h true
  omega

/-- Local inputs for the nonmatching size-eight sources. The order
condition is the weak cell order given by the witness lemma, with the
two-slot shift undone. The three counts are point loads and the marked
base bound, before charging endpoints. -/
def plusCells (E : List Int) := depth (E.map fun k => (k-2,1))
def extra (t k : Int) := 32 + 4 * (3 + t / 8 - k).toNat
def baseHits (T : Rect) (k : Int) (s : Source) :=
  properHit T true .eight (slice k) s ∧ s.base = true
def negCorner (T : Rect) (k : Int) (e : Bool) (s : Source) :=
  diagonal T .eight (slice k) e s ∧ s.sign = false

structure EightDepth (T : Rect) (t : Int) (d : Bool) (W : Nat)
    (U : List Source) (E : List Int) : Prop where
  order : ∀ s ∈ U, properHit T d .eight (group E) s →
    if d then s.slot - 2*dir s.sign ≤ t/8 else t/8 ≤ s.slot - 2*dir s.sign
  positive : ∀ e, count U (fun s => diagonal T .eight (group E) e s ∧
    s.sign = true) ≤ plusCells E * (8*W)
  negative : d = true → ∀ k ∈ E, ∀ e, count U (negCorner T k e) ≤ 16*(8*W)
  outside : d = true → ∀ k ∈ E,
    count U (baseHits T k) ≤ 2*(3 + t/8 - k).toNat*(8*W)

theorem eightSign {E : List Int} (h : EightDepth T t d W U E)
    (hv : ∀ s ∈ U, s.valid d T) (hk : ∀ k ∈ E, t/8-1 ≤ k ∧ k ≤ t/8+1)
    {s : Source} (hs : s ∈ U) (hp : properHit T d .eight (group E) s) :
    d = true ∧ s.base = true := by
  have hm := hv s hs
  have hn := hm.2.2.2.1 hp.1
  have ho := h.order s hs hp
  have ht := hk s.slot hp.2.1
  have eq : s.sign = d := by
    cases d <;> cases hsign : s.sign <;> simp [hsign,dir] at ho ⊢ <;> omega
  have hb : s.base = true := by
    cases e : s.base
    · exact False.elim (hn ⟨e,eq⟩)
    · rfl
  exact ⟨eq.symm.trans (hm.2.1 hb),hb⟩

theorem eightBound {E : List Int} (h : EightDepth T t d W U E)
    (hv : ∀ s ∈ U, s.valid d T) (hk : ∀ k ∈ E, t/8-1 ≤ k ∧ k ≤ t/8+1) :
    count (tokens U) (part T d .eight (group E)) ≤ otherCost t d E * (8*W) := by
  have pre := tokenBound .eight (group E) hv
  have sig := fun s hs hp => eightSign h hv hk (s:=s) hs hp
  cases d
  · have diag (e : Bool) : count U (diagonal T .eight (group E) e) ≤ plusCells E*(8*W) := by
      refine Nat.le_trans (count_mono ?_) (h.positive e)
      intro s hs hc
      refine ⟨hc,?_⟩
      have hm := hv s hs
      cases hx : s.base
      · cases sy : s.sign with
        | false => exact False.elim (hm.2.2.2.1 hc.1 ⟨hx,sy⟩)
        | true => rfl
      · exact hm.2.1 hx
    have zero : count U (properHit T false .eight (group E)) ≤ 0 := by
      have zl := count_mono (L:=U) (p:=properHit T false .eight (group E))
        (q:=fun _ => False) (fun s hs hp => Bool.false_ne_true (sig s hs hp).1)
      simpa [count, ind, total_const] using zl
    have := diag true
    have := diag false
    change _ ≤ (2 * plusCells E + 0) * (8*W)
    rw [Nat.add_zero,Nat.mul_assoc]; omega
  · have diag (e : Bool) : count U (diagonal T .eight (group E) e) ≤
        plusCells E*(8*W) + total E (fun _ => 16*(8*W)) := by
      let p := fun s => diagonal T .eight (group E) e s
      let a := fun s => p s ∧ s.sign = true
      let z := fun s => p s ∧ s.sign = false
      have splitCount : count U p ≤ count U a + count U z := by
        unfold count
        rw [← total_add]
        apply total_mono
        intro s _
        cases he : s.sign <;> simp [a,z,he,ind]
      refine Nat.le_trans splitCount (Nat.add_le_add (h.positive e) ?_)
      refine Nat.le_trans (cover (ks:=E) (fun k => negCorner T k e) ?_) ?_
      · exact fun s _ hs => ⟨s.slot,hs.1.2.1,⟨hs.1.1,rfl,hs.1.2.2⟩,hs.2⟩
      · exact total_mono (fun k hm => h.negative rfl k hm e)
    have properB : count U (properHit T true .eight (group E)) ≤
        total E (fun k => 2 * (3+t/8-k).toNat*(8*W)) := by
      refine Nat.le_trans (cover (ks:=E) (baseHits T) ?_) (total_mono (h.outside rfl))
      exact fun s hs hp => ⟨s.slot,hp.2.1,⟨hp.1,rfl,hp.2.2⟩,(sig s hs hp).2⟩
    have crunch : 2 * total E (fun _ => 16*(8*W)) +
        2*total E (fun k => 2*(3+t/8-k).toNat*(8*W)) =
        (total E (extra t))*(8*W) := by
      rw [← total_mul, ← total_mul, ← total_add, Nat.mul_comm (total E _), ← total_mul]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      unfold extra
      rw [Nat.mul_add (8*W), Nat.mul_comm (8*W) 32, Nat.mul_comm (8*W),
        Nat.mul_assoc 2 16, Nat.mul_assoc 2 4] <;> ac_rfl
    have := diag true
    have := diag false
    change _ ≤ (2 * plusCells E + total E (extra t)) * (8*W)
    rw [Nat.add_mul,Nat.mul_assoc]; omega

end
end ColoringRectangles.Promotion
