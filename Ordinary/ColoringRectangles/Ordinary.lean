module

public import ColoringRectangles.Layer
public import ColoringRectangles.Geometry
public import ColoringRectangles.Rounds

@[expose] public section

/-!
# From a round of slot assignments to an ordinary coloring

The only construction hypothesis of the final theorem is a round of
assignments for each residual subfamily. Its fields are local inequalities
on rectangles, slots and neighbors. None of the fields ask for a coloring,
a depth decrease, a list of rounds, or a bound on the total number of colors.
The arguments are existential. In particular this module does not establish
the running time of the partition algorithm.
-/

namespace ColoringRectangles.Ordinary

open Layer

variable {α : Type}

/-- Auxiliary restriction of an indexed family. -/
noncomputable def select (l : List α) (p : α → Prop) : List α := by
  classical
  exact l.filter fun a => decide (p a)

/-- Count indices with a property. -/
noncomputable def count (l : List α) (p : α → Prop) : Nat := (select l p).length

@[simp] theorem mem_select {l : List α} {p : α → Prop} {a : α} :
    a ∈ select l p ↔ a ∈ l ∧ p a := by
  classical
  simp [select]

theorem select_sub {l : List α} {p : α → Prop} : (select l p).Sublist l := by
  classical
  exact List.filter_sublist

open Classical in
theorem count_cons (a : α) (l : List α) (p : α → Prop) :
    count (a :: l) p = (if p a then 1 else 0) + count l p := by
  classical
  by_cases ha : p a <;> simp [count, select, ha, Nat.add_comm]

theorem count_add {l : List α} {p q r : α → Prop}
    (hp : ∀ a ∈ l, p a → r a) (hq : ∀ a ∈ l, q a → r a)
    (disj : ∀ a ∈ l, p a → q a → False) :
    count l p + count l q ≤ count l r := by
  classical
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have tail := ih
      (fun b hb => hp b (.tail _ hb))
      (fun b hb => hq b (.tail _ hb))
      (fun b hb => disj b (.tail _ hb))
    have headp := hp a (.head _)
    have headq := hq a (.head _)
    have excl := disj a (.head _)
    rw [count_cons, count_cons, count_cons]
    split <;> split <;> split <;> first | omega | contradiction | solve_by_elim

theorem count_mono {l : List α} {p q : α → Prop} (h : ∀ a ∈ l, p a → q a) :
    count l p ≤ count l q := by
  have h' := count_add h (q := fun _ => False) (by simp) (by simp)
  omega

theorem count_sub {s l : List α} (h : s.Sublist l) (p : α → Prop) :
    count s p ≤ count l p := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [count_cons]; omega
  | cons_cons a _ ih => rw [count_cons, count_cons]; omega

theorem count_compl (l : List α) (p : α → Prop) :
    count l p + count l (fun i => ¬p i) = l.length := by
  classical
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [count_cons, count_cons, List.length_cons]
    by_cases hp : p a <;> simp only [hp, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> omega

theorem count_pos {l : List α} {p : α → Prop} {a : α} (ha : a ∈ l) (h : p a) :
    0 < count l p := by
  have hmem : a ∈ select l p := mem_select.mpr ⟨ha,h⟩
  exact List.length_pos_of_mem hmem

theorem count_inside {l : List α} {p : α → Prop} (h : ∀ a ∈ l, p a) :
    count l p = l.length := by
  classical
  unfold count select
  rw [List.filter_eq_self.mpr (by simpa using h)]

theorem count_of_sub {s l : List α} {p q : α → Prop} (h : s.Sublist l)
    (hp : ∀ a ∈ s, p a → q a) : count s p ≤ count l q :=
  Nat.le_trans (count_mono hp) (count_sub h q)

theorem select_shorter {s : List α} {p : α → Prop} {a : α} (ha : a ∈ s) (hp : p a) :
    (select s (fun i => ¬ p i)).length < s.length := by
  change count s (fun i => ¬p i) < _
  have := count_pos ha hp
  have := count_compl s p
  omega

private theorem longest (s : List α) (f : α → Nat) (ne : s ≠ []) :
    ∃ a ∈ s, ∀ i ∈ s, f i ≤ f a := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    by_cases he : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨b, hb, hh⟩ := ih he
    by_cases h : f b ≤ f a
    · refine ⟨a, .head _, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hl
      · exact Nat.le_refl _
      · exact Nat.le_trans (hh _ hl) h
    · refine ⟨b, .tail a hb, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hl
      · omega
      · exact hh _ hl

/-- Rectangle depth represented by a list. Distinct indices distinguish
identical rectangles. -/
def Depth (R : α → Rect) (l : List α) (w : Nat) : Prop :=
  ∀ x y, count l (fun i => (R i).atPoint x y) ≤ w

/-- An edge is precisely two different indices with a common point. -/
def Edge (R : α → Rect) (i j : α) : Prop :=
  i ≠ j ∧ ∃ x y, (R i).atPoint x y ∧ (R j).atPoint x y

def ProperOn (R : α → Rect) (l : List α) (c : α → Nat) (k : Nat) : Prop :=
  (∀ i ∈ l, c i < k) ∧ ∀ i ∈ l, ∀ j ∈ l, Edge R i j → c i ≠ c j

/-- Twice the number of edges on an indexed subfamily. -/
noncomputable def degreeSum (R : α → Rect) (l : List α) : Nat :=
  (l.map fun i => count l (Edge R i)).sum

theorem edge_symm {R : α → Rect} {i j : α} (h : Edge R i j) : Edge R j i := by
  obtain ⟨hne, x, y, hi, hj⟩ := h
  exact ⟨Ne.symm hne, x, y, hj, hi⟩

/-- Half-open integer intervals of available slots. Assignments are
translated by the common leftmost slot before using them here. -/
structure Window where
  start : Nat
  size : Nat
  pos : 0 < size

def Window.has (I : Window) (s : Nat) : Prop :=
  I.start ≤ s ∧ s < I.start + I.size

def Window.inside (I J : Window) : Prop :=
  ∀ s, I.has s → J.has s

/-- Geometric containment of the second rectangle in the first. -/
def Encloses (S T : Rect) : Prop :=
  ∀ x y, T.atPoint x y → S.atPoint x y

/-- Conditions at the end of the tree traversal. Only the relevant
pointwise part of the density estimate for starting nodes is needed.
The leaf condition concerns each nonempty induced subfamily in one slot.
The slot function on delayed indices is unused. -/
structure Round (R : α → Rect) (l : List α) (w : Nat) where
  start : α → Window
  delay : α → Prop
  slot : α → Nat
  laminar : ∀ i ∈ l, ∀ j ∈ l, (start i).size ≤ (start j).size →
    ∀ s, (start i).has s → (start j).has s → (start i).inside (start j)
  density : ∀ i ∈ l, delay i → ∀ x y, (R i).atPoint x y →
    count l (fun j => (R j).atPoint x y ∧ (start j).inside (start i)) ≤ 96*(start i).size
  support : ∀ i ∈ l, delay i →
    5963*(start i).size ≤ 10*count l
      (fun j => ¬delay j ∧ Encloses (R j) (R i) ∧ (start i).has (slot j))
  range : ∀ i ∈ l, ¬delay i → slot i < w
  leaf : ∀ s, ∀ t : List α, t.Sublist l → t ≠ [] →
    (∀ i ∈ t, ¬delay i ∧ slot i = s) → degreeSum R t < 8590*t.length

namespace Round

variable {R : α → Rect} {l : List α} {w : Nat} (r : Round R l w)

noncomputable def residual : List α := select l r.delay
noncomputable def admitted : List α := select l (fun i => ¬r.delay i)

@[simp] theorem mem_residual {i : α} : i ∈ r.residual ↔ i ∈ l ∧ r.delay i := mem_select
@[simp] theorem mem_admitted {i : α} : i ∈ r.admitted ↔ i ∈ l ∧ ¬r.delay i := mem_select

/-- The budget available at a point from the union of the start windows
of a group of postponed rectangles. -/
def available (x y : Nat) (t : List α) (j : α) : Prop :=
  ¬r.delay j ∧ (R j).atPoint x y ∧ ∃ i ∈ t, (r.start i).has (r.slot j)

/-- Peel one maximal window at a time. For each 96 units of postponed
depth one needs at least 596.3 distinct admitted containers through the
point, counting each admitted rectangle at most once. -/
theorem postponed_cost (x y : Nat) (t : List α) (hs : t.Sublist l)
    (ht : ∀ i ∈ t, r.delay i ∧ (R i).atPoint x y) :
    5963*t.length ≤ 960*count l (r.available x y t) := by
  suffices ∀ n, ∀ u : List α, u.length ≤ n → u.Sublist l →
      (∀ i ∈ u, r.delay i ∧ (R i).atPoint x y) →
      5963*u.length ≤ 960*count l (r.available x y u) from
    this t.length t (Nat.le_refl _) hs ht
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu su au
    by_cases he : u = []
    · simp [he]
    obtain ⟨i,hi,hiMax⟩ := longest u (fun a => (r.start a).size) he
    let p := fun j => (r.start j).inside (r.start i)
    let rest := select u (fun j => ¬p j)
    have sl : rest.Sublist u := select_sub
    have pi : p i := fun _ h => h
    have shrink : rest.length < u.length := select_shorter hi pi
    have tail := ih rest.length (Nat.lt_of_lt_of_le shrink hu)
      rest (Nat.le_refl _) (sl.trans su) (fun j hj => au j (sl.subset hj))
    obtain ⟨di,ci⟩ := au i hi
    have hl := su.subset hi
    have group : count u p ≤ 96*(r.start i).size := by
      exact Nat.le_trans (count_of_sub su (fun j hj h => And.intro (au j hj).2 h))
        (r.density i hl di x y ci)
    let c := fun j => ¬r.delay j ∧ Encloses (R j) (R i) ∧ (r.start i).has (r.slot j)
    have pay : 5963*(r.start i).size ≤ 10*count l c := r.support i hl di
    have add : count l c + count l (r.available x y rest) ≤
        count l (r.available x y u) := by
      apply count_add
      · intro j _ h
        exact ⟨h.1, h.2.1 x y ci, i, hi, h.2.2⟩
      · rintro j _ ⟨dj,cj,a,ha,sa⟩
        exact ⟨dj,cj,a,sl.subset ha,sa⟩
      · rintro j _ h ⟨_,_,a,ha,sa⟩
        obtain ⟨ma,na⟩ := mem_select.mp ha
        exact na (r.laminar a (su.subset ma) i hl (hiMax a ma) (r.slot j) sa h.2.2)
    have split : count u p + rest.length = u.length := count_compl u p
    omega

theorem residual_depth (hd : Depth R l w) : Depth R r.residual (960*w / 6923) := by
  intro x y
  let p := fun i => (R i).atPoint x y
  let t := select r.residual p
  have hs : t.Sublist r.residual := select_sub
  have sr : r.residual.Sublist l := select_sub
  have ht : ∀ i ∈ t, r.delay i ∧ (R i).atPoint x y := by
    intro i hi
    obtain ⟨hr,hp⟩ := mem_select.mp hi
    exact ⟨(r.mem_residual.mp hr).2,hp⟩
  have hcost := r.postponed_cost x y t (hs.trans sr) ht
  let q := fun i => r.delay i ∧ p i
  have hsub : t.length ≤ count l q := by
    rw [← count_inside ht]
    exact count_sub (hs.trans sr) _
  have hw : count l q + count l (r.available x y t) ≤ w := by
    apply Nat.le_trans _ (hd x y)
    exact count_add (fun _ _ a => a.2) (fun _ _ a => a.2.1)
      (fun _ _ a b => b.1 a.1)
  change t.length ≤ 960*w / 6923
  omega

end Round

private theorem missing_number (l : List Nat) {k : Nat} (h : l.length < k) :
    ∃ x, x < k ∧ x ∉ l := by
  have aux : ∀ u : List Nat, u.Nodup → ∀ t : List Nat, u ⊆ t → u.length ≤ t.length := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro hn t hs
      obtain ⟨ha,hu⟩ := List.nodup_cons.mp hn
      have hat : a ∈ t := hs (.head _)
      have sub : u ⊆ t.erase a := by
        intro b hb
        have hne : b ≠ a := by intro hba; subst b; contradiction
        exact (List.mem_erase_of_ne hne).mpr (hs (.tail _ hb))
      have htail := ih hu (t.erase a) sub
      have pos := List.length_pos_of_mem hat
      rw [List.length_erase, if_pos hat] at htail
      rw [List.length_cons]
      omega
  apply Classical.byContradiction
  intro hno
  have sub : List.range k ⊆ l := by
    intro i hi
    exact Classical.byContradiction (fun hni => hno ⟨i,List.mem_range.mp hi,hni⟩)
  have h' := aux (List.range k) List.nodup_range l sub
  rw [List.length_range] at h'
  omega

private theorem min_degree {R : α → Rect} {t : List α} {k : Nat}
    (h : degreeSum R t < k*t.length) : ∃ i ∈ t, count t (Edge R i) < k := by
  apply Classical.byContradiction
  intro hn
  have le : ∀ z : List α, z ⊆ t → k*z.length ≤
      (z.map fun i => count t (Edge R i)).sum := by
    intro z
    induction z with
    | nil => simp
    | cons i l ih =>
      intro hs
      have hhead : k ≤ count t (Edge R i) := Nat.le_of_not_gt (fun hv => hn ⟨i,hs (.head _),hv⟩)
      have htail := ih (fun _ ha => hs (.tail _ ha))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact Nat.not_le_of_lt h (le t (fun _ ha => ha))

/-- The strict bound on the average degree of every nonempty induced
subgraph suffices for an ordinary coloring. The proof removes a vertex
and inserts it using a missing neighbor color. -/
theorem greedy {R : α → Rect} {l : List α} {k : Nat}
    (h : ∀ t : List α, t.Sublist l → t ≠ [] → degreeSum R t < k*t.length) :
    ∃ c, ProperOn R l c k := by
  classical
  suffices ∀ n, ∀ s : List α, s.length ≤ n → s.Sublist l → ∃ c, ProperOn R s c k from
    this l.length l (Nat.le_refl _) (List.Sublist.refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s len sl
    by_cases he : s = []
    · subst s; exact ⟨fun _ => 0, by simp [ProperOn]⟩
    obtain ⟨a,ha,hdeg⟩ := min_degree (h s sl he)
    let t := select s (fun i => ¬i = a)
    have sub : t.Sublist s := select_sub
    have hlt : t.length < s.length := select_shorter (p := fun i => i = a) ha rfl
    obtain ⟨c,hc,hp⟩ := ih t.length (Nat.lt_of_lt_of_le hlt len)
      t (Nat.le_refl _) (sub.trans sl)
    obtain ⟨u,hu,hu'⟩ := missing_number ((select s (Edge R a)).map c)
      (k := k) (by rw [List.length_map]; exact hdeg)
    have diff : ∀ i ∈ s, Edge R a i → u ≠ c i := by
      intro i hi adj eq
      apply hu'
      exact List.mem_map.mpr ⟨i,mem_select.mpr ⟨hi,adj⟩,eq.symm⟩
    refine ⟨fun i => if i = a then u else c i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · exact hu
      · rename_i hne
        exact hc i (mem_select.mpr ⟨hi,hne⟩)
    · intro i hi j hj adj
      by_cases ha₁ : i = a
      · subst i
        have hne : j ≠ a := Ne.symm adj.1
        simpa [hne] using diff j hj adj
      by_cases ha₂ : j = a
      · subst j
        simpa [ha₁] using Ne.symm (diff i hi (edge_symm adj))
      · simpa only [if_neg ha₁, if_neg ha₂] using
          hp i (mem_select.mpr ⟨hi,ha₁⟩) j (mem_select.mpr ⟨hj,ha₂⟩) adj

/-- Admitted indices use at most 8590 colors per slot. -/
theorem Round.admitted_coloring {R : α → Rect} {l : List α} {w : Nat}
    (r : Round R l w) : ∃ c, ProperOn R r.admitted c (8590*w) := by
  let s := fun k => select l (fun i => ¬r.delay i ∧ r.slot i = k)
  have existsCol : ∀ k, ∃ c, ProperOn R (s k) c 8590 := by
    intro k
    apply greedy
    intro t ht he
    have sub : (s k).Sublist l := select_sub
    exact r.leaf k t (ht.trans sub) he (fun _ hi => (mem_select.mp (ht.subset hi)).2)
  let c := fun k => Classical.choose (existsCol k)
  have proper : ∀ k, ProperOn R (s k) (c k) 8590 :=
    fun k => Classical.choose_spec (existsCol k)
  have mem : ∀ i ∈ r.admitted, i ∈ s (r.slot i) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := r.mem_admitted.mp hi
    exact mem_select.mpr ⟨h₁,h₂,rfl⟩
  have bound : ∀ i ∈ r.admitted, c (r.slot i) i < 8590 :=
    fun i hi => (proper _).1 i (mem i hi)
  refine ⟨fun i => 8590*r.slot i + c (r.slot i) i, ?_, ?_⟩
  · intro i hi
    dsimp only
    have val := bound i hi
    obtain ⟨h₁,h₂⟩ := r.mem_admitted.mp hi
    have := r.range i h₁ h₂
    omega
  · intro i hi j hj edge eq
    dsimp only at eq
    have bi := bound i hi
    have bj := bound j hj
    have same : r.slot i = r.slot j := by omega
    have mi := mem i hi
    rw [same] at mi eq
    exact (proper _).2 i mi j (mem j hj) edge (Nat.add_left_cancel eq)

/-- A single family of geometric assignment procedures for all nonempty
residual sublists and positive upper bounds on their depth. -/
def RoundsAvailable (R : α → Rect) (l : List α) : Prop :=
  ∀ t : List α, t.Sublist l → t ≠ [] → ∀ d, 0 < d → Depth R t d → Nonempty (Round R t d)

private theorem join_colors {R : α → Rect} {l : List α} {w k : Nat} (r : Round R l w)
    {c d : α → Nat} (hc : ProperOn R r.admitted c (8590*w))
    (hd : ProperOn R r.residual d k) :
    ∃ f, ProperOn R l f (8590*w+k) := by
  classical
  refine ⟨fun i => if r.delay i then 8590*w+d i else c i, ?_, ?_⟩
  · intro i hi
    by_cases h : r.delay i
    · have hk := hd.1 i (r.mem_residual.mpr ⟨hi,h⟩)
      simp only [if_pos h]
      omega
    · have hk := hc.1 i (r.mem_admitted.mpr ⟨hi,h⟩)
      simp only [if_neg h]
      omega
  · intro i hi j hj edge
    by_cases a : r.delay i
    · have mi := r.mem_residual.mpr ⟨hi,a⟩
      by_cases b : r.delay j
      · simp only [if_pos a, if_pos b]
        exact fun eq => hd.2 i mi j (r.mem_residual.mpr ⟨hj,b⟩) edge (Nat.add_left_cancel eq)
      · have low := hc.1 j (r.mem_admitted.mpr ⟨hj,b⟩)
        simp only [if_pos a,if_neg b]
        omega
    · have mi := r.mem_admitted.mpr ⟨hi,a⟩
      by_cases b : r.delay j
      · have low := hc.1 i mi
        simp only [if_neg a,if_pos b]
        omega
      · simp only [if_neg a,if_neg b]
        exact hc.2 i mi j (r.mem_admitted.mpr ⟨hj,b⟩) edge

/-- The run exists by induction on depth. An empty residual family may
terminate before the numerical upper bound on its depth has reached 0. -/
theorem run {R : α → Rect} {l : List α} (ha : RoundsAvailable R l) (w : Nat)
    (t : List α) (hs : t.Sublist l) (hd : Depth R t w) :
    ∃ k c, Rounds.Ledger w k ∧ ProperOn R t c k := by
  induction w using Nat.strongRecOn generalizing t with
  | ind w ih =>
    by_cases he : t = []
    · subst t
      by_cases hw : w = 0
      · subst w
        exact ⟨0, fun _ => 0, .done, by simp [ProperOn]⟩
      · exact ⟨0 + 0, fun _ => 0,
          .more (v := 0) (by omega) (by omega) .done, by simp [ProperOn]⟩
    have pos : 0 < w := by
      obtain ⟨i,hi⟩ := Classical.byContradiction (p := ∃ i, i ∈ t) (by
        intro hn; exact he (List.eq_nil_iff_forall_not_mem.mpr (fun i hi => hn ⟨i,hi⟩)))
      have hpoint : (R i).atPoint (R i).left (R i).bottom :=
        ⟨⟨Nat.le_refl _,(R i).widthOK⟩,⟨Nat.le_refl _,(R i).heightOK⟩⟩
      exact Nat.lt_of_lt_of_le
        (count_pos hi (p := fun j => (R j).atPoint (R i).left (R i).bottom) hpoint)
        (hd _ _)
    obtain ⟨r⟩ := ha t hs he w pos hd
    obtain ⟨c,hc⟩ := r.admitted_coloring
    have dec : 960*w / 6923 < w := by omega
    have sub : r.residual.Sublist t := select_sub
    obtain ⟨k,d,ledger,hcol⟩ := ih _ dec r.residual (sub.trans hs) (r.residual_depth hd)
    obtain ⟨f,hf⟩ := join_colors r hc hcol
    exact ⟨8590*w + k, f, .more (by omega) (Nat.le_refl _) ledger, hf⟩

theorem color_of_rounds {R : α → Rect} {l : List α} {w : Nat}
    (ha : RoundsAvailable R l) (hd : Depth R l w) :
    ∃ c, ProperOn R l c (59468570*w / 5963) := by
  obtain ⟨k,c,ledger,hc⟩ := run ha w l (List.Sublist.refl _) hd
  have bound := Rounds.totalColors ledger
  refine ⟨c,?_,hc.2⟩
  intro i hi
  have := hc.1 i hi
  omega

private theorem depth_of_indices {n w : Nat} {R : Fin n → Rect} (hd : DepthAtMost R w) :
    Depth R (List.finRange n) w := by
  intro x y
  let p := fun i => (R i).atPoint x y
  let t := select (List.finRange n) p
  have nodup : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    rw [List.getElem_finRange, List.getElem_finRange]
    exact fun eq => Nat.ne_of_lt hlt (congrArg Fin.val eq)
  have sub : t.Sublist (List.finRange n) := select_sub
  have pair := List.pairwise_iff_getElem.mp (sub.nodup nodup)
  change t.length ≤ w
  apply Nat.le_of_not_gt
  intro hlt
  let f : Fin (w+1) → Fin n := fun k => t[k.val]'(by omega)
  have all : ∀ k, (R (f k)).atPoint x y := by
    intro k
    exact (mem_select.mp (List.getElem_mem (l:=t) (n:=k.val) (by omega))).2
  obtain ⟨a,b,hab,eq⟩ := hd x y f all
  have ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_cases h : a.val < b.val
  · exact pair _ _ (by omega) (by omega) h eq
  · exact pair b.val a.val (by omega) (by omega) (by omega) eq.symm

/-- Conditional ordinary coloring theorem, in the same rectangle and
depth model as Layer. The result is a map into a finite palette, on all
indices, including the empty input. -/
theorem ordinary {n w : Nat} (R : Fin n → Rect) (hd : DepthAtMost R w)
    (ha : RoundsAvailable R (List.finRange n)) :
    ∃ c : Fin n → Fin (59468570*w / 5963), ∀ i j x y,
      (R i).atPoint x y → (R j).atPoint x y → c i = c j → i = j := by
  obtain ⟨c,hc,proper⟩ := color_of_rounds ha (depth_of_indices hd)
  have all : ∀ i : Fin n, i ∈ List.finRange n := by
    intro i
    have len : i.val < (List.finRange n).length := by rw [List.length_finRange]; exact i.isLt
    exact List.mem_iff_getElem.mpr ⟨i.val,len,by rw [List.getElem_finRange]; exact Fin.ext rfl⟩
  refine ⟨fun i => ⟨c i,hc i (all i)⟩, ?_⟩
  intro i j x y hi hj heq
  exact Classical.byContradiction (fun hne =>
    proper i (all i) j (all j) ⟨hne,x,y,hi,hj⟩ (congrArg Fin.val heq))

/-! ## Leaves of the allocation tree -/

/-- The number of unordered edges, counting by the first endpoint in
the list. An edge never counts twice. Only duplicate-free lists are
needed in the application. -/
noncomputable def edges (R : α → Rect) : List α → Nat
  | [] => 0
  | a :: l => count l (Edge R a) + edges R l

private theorem row_step (R : α → Rect) (a : α) (l t : List α) :
    (t.map fun i => count (a :: l) (Edge R i)).sum =
    count t (Edge R a) + (t.map fun i => count l (Edge R i)).sum := by
  classical
  induction t with
  | nil => simp [count,select]
  | cons i t ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,count_cons,count_cons]
    by_cases h : Edge R i a
    · simp only [if_pos h, if_pos (edge_symm h)]
      omega
    · have h' : ¬Edge R a i := fun e => h (edge_symm e)
      simp only [if_neg h,if_neg h']
      omega

theorem handshake (R : α → Rect) (l : List α) :
    degreeSum R l = 2 * edges R l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold degreeSum at ih ⊢
    rw [List.map_cons,List.sum_cons, row_step R a t t, ih, edges, count_cons,
      if_neg (show ¬Edge R a a from fun h => h.1 rfl)]
    omega

/-- Exact rational replacement for the exponential bound in the proof.
No approximations to real numbers are used. -/
theorem reverse_bernoulli (k h : Nat) (hsmall : 2*h ≤ k) :
    (k-2*h)*(k+2)^h ≤ k*k^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (by omega)
    have h1 : (k-2*(h+1))*(k+2) ≤ k*(k-2*h) := by
      have h2 := Nat.mul_le_mul_left 2 (Nat.sub_le k (2*(h+1)))
      have h3 : k-2*(h+1)+2 = k-2*h := by omega
      rw [← h3,Nat.mul_add k _ 2, Nat.mul_add, Nat.mul_comm _ k,
        Nat.mul_comm (k-2*(h+1)) 2, Nat.mul_comm k 2]
      omega
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = ((k-2*(h+1))*(k+2))*(k+2)^h := by ac_rfl
      _ ≤ (k*(k-2*h))*(k+2)^h := Nat.mul_le_mul_right _ h1
      _ = k*((k-2*h)*(k+2)^h) := by ac_rfl
      _ ≤ k*(k*k^h) := Nat.mul_le_mul_left _ prev
      _ = _ := by ac_rfl

theorem leaf_fraction (k h : Nat) (hk : k = 100000*(h+1)) :
    42949*(k+2)^h < 42950*k^h := by
  have h1 := reverse_bernoulli k h (by omega)
  have h2 : k*42949 < 42950*(k-2*h) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=k)
  calc
    _ = (k*42949)*(k+2)^h := by ac_rfl
    _ < (42950*(k-2*h))*(k+2)^h :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))
    _ = 42950*((k-2*h)*(k+2)^h) := by ac_rfl
    _ ≤ 42950*(k*k^h) := Nat.mul_le_mul_left _ h1
    _ = _ := by ac_rfl

/-- The invariant at a leaf after admission. Its future costs are zero.
This proves the strict average-degree input of the greedy lemma. -/
theorem leaf_density {R : α → Rect} {t : List α} {k h : Nat} (he : t ≠ [])
    (hk : k = 100000*(h+1))
    (inv : 10*k^h*edges R t ≤ 42949*(k+2)^h*t.length) :
    degreeSum R t < 8590*t.length := by
  have lt := Nat.lt_of_le_of_lt inv
    (Nat.mul_lt_mul_of_pos_right (leaf_fraction k h hk) (List.length_pos_iff.mpr he))
  have pair : k^h*(10*edges R t) < k^h*(42950*t.length) := by
    calc
      _ = 10*k^h*edges R t := by ac_rfl
      _ < 42950*k^h*t.length := lt
      _ = _ := by ac_rfl
  have := Nat.lt_of_mul_lt_mul_left pair
  rw [handshake]
  omega

/-! ## The admission inequality at a tree node

Work in integer units of one twentieth of an edge, times any further
denominator d. This accommodates half and quarter edge shares as well as
the rational A, B and Q in the paper. All sums count indexed rectangles.
-/

def total (l : List α) (f : α → Nat) := (l.map f).sum
def shares (s : α → α → Nat) (l m : List α) := total l (fun i => total m (s i))

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : α) (l : List α) (f : α → Nat) :
    total (a::l) f = f a + total l f := rfl

theorem total_add (l : List α) (f g : α → Nat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons, total_cons, total_cons, ih]
    omega

theorem total_append (l m : List α) (f : α → Nat) :
    total (l++m) f = total l f + total m f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append,total_cons,total_cons,ih]
    omega

theorem total_scale (l : List α) (d : Nat) (f : α → Nat) :
    total l (fun i => d*f i) = d*total l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [total_cons,total_cons,ih,Nat.mul_add]

theorem total_mono (l : List α) {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h _ (.head _)) (ih (fun _ hi => h _ (.tail _ hi)))

theorem total_const (l : List α) (v : Nat) : total l (fun _ => v) = v*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [total_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem shares_rev (s : α → α → Nat) (l m : List α) :
    total l (fun i => total m (fun j => s j i)) = shares s m l := by
  induction m with
  | nil =>
    change total l (fun _ => 0) = 0
    rw [total_const,Nat.zero_mul]
  | cons a m ih =>
    change total l (fun i => s a i + total m (fun j => s j i)) = total l (s a) + shares s m l
    rw [total_add,ih]

theorem edges_append (R : α → Rect) (l m : List α) :
    edges R (l++m) = edges R l + edges R m + total l (fun i => count m (Edge R i)) := by
  induction l with
  | nil => simp [edges]
  | cons a l ih =>
    have count_app : count (l++m) (Edge R a) = count l (Edge R a) + count m (Edge R a) := by
      classical
      simp [count,select,List.filter_append]
    rw [List.cons_append, edges, count_app, ih, edges,total_cons]
    omega

/-- One row of the edge accounting. Only neighbors in the designated
exception relation may escape the charge matrix. -/
private theorem row_payment (R : α → Rect) (s : α → α → Nat) (d : Nat)
    (a : α) (m : List α) (exc : α → Prop)
    (paid : ∀ j ∈ m, Edge R a j → ¬exc j → d ≤ s a j + s j a) :
    d*count m (Edge R a) ≤ total m (s a) + total m (fun j => s j a) + d*count m exc := by
  classical
  induction m with
  | nil => simp [count,select]
  | cons j m ih =>
    have rem := ih (fun b hb => paid _ (.tail _ hb))
    have here := paid j (.head _)
    rw [count_cons,total_cons,total_cons,count_cons,Nat.mul_add,Nat.mul_add d _ (count m exc)]
    by_cases he : Edge R a j
    · by_cases hx : exc j
      · simp only [if_pos he,if_pos hx,Nat.mul_one]
        omega
      · have hv := here he hx
        simp only [if_pos he,if_neg hx,Nat.mul_one,Nat.mul_zero]
        omega
    · simp only [if_neg he,Nat.mul_zero]
      omega

theorem mixed_payment (R : α → Rect) (s : α → α → Nat) (d : Nat)
    (l m : List α) (exc : α → α → Prop)
    (paid : ∀ i ∈ l, ∀ j ∈ m, Edge R i j → ¬exc i j → d ≤ s i j + s j i) :
    d*total l (fun i => count m (Edge R i)) ≤
      shares s l m + shares s m l + d*total l (fun i => count m (exc i)) := by
  have bound := total_mono l (fun i hi => row_payment R s d i m (exc i) (paid i hi))
  rw [total_scale, total_add, total_add, total_scale, shares_rev s l m] at bound
  exact bound

theorem internal_payment (R : α → Rect) (s : α → α → Nat) (d : Nat) (l : List α)
    (paid : ∀ i ∈ l, ∀ j ∈ l, Edge R i j → d ≤ s i j + s j i) :
    d*edges R l ≤ shares s l l := by
  have bound := mixed_payment R s d l l (fun _ _ => False)
    (fun i hi j hj edge _ => paid i hi j hj edge)
  have nil : count l (fun _ => False) = 0 := by simp [count, select]
  change d*degreeSum R l ≤ shares s l l + shares s l l +
    d*total l (fun _ => count l (fun _ => False)) at bound
  rw [nil,total_const,Nat.zero_mul,Nat.mul_zero,handshake,← Nat.mul_assoc,Nat.mul_comm d 2,
    Nat.mul_assoc 2] at bound
  omega

/-- These are the accounting conditions on the old and new parts of one
induced subfamily. The charge s i j is paid by i. Before and after are
the costs of pairs to starters at the node or deeper, and strictly deeper,
respectively. A new vertex may have exempt edges only to old containers. -/
structure Admission (R : α → Rect) (old new : List α) (d size : Nat)
    (s : α → α → Nat) (before after : α → Nat) : Prop where
  internal : ∀ i ∈ new, ∀ j ∈ new, Edge R i j → 20*d ≤ s i j + s j i
  mixed : ∀ i ∈ new, ∀ j ∈ old, Edge R i j → ¬Encloses (R j) (R i) →
    20*d ≤ s i j + s j i
  transfer : ∀ j ∈ old, after j + total new (s j) ≤ before j
  budget : ∀ i ∈ new, after i + total old (s i) + total new (s i) ≤ 73972*d*size
  few : ∀ i ∈ new, 10*count old (fun j => Encloses (R j) (R i)) ≤ 5963*size

noncomputable def cost (R : α → Rect) (t : List α) (d : Nat) (b : α → Nat) :=
  20*d*edges R t + total t b

/-- The admission inequality in Section 5, including the complete graph
edges between the two parts and all prior and future costs. -/
theorem admission {R : α → Rect} {old new : List α} {d size : Nat}
    {s : α → α → Nat} {before after : α → Nat}
    (h : Admission R old new d size s before after) :
    cost R (new++old) d after ≤ cost R old d before + 85898*d*size*new.length := by
  let exc := fun i j => Encloses (R j) (R i)
  have cross := mixed_payment R s (20*d) new old exc h.mixed
  have inside := internal_payment R s (20*d) new h.internal
  have move := total_mono old h.transfer
  rw [total_add] at move
  change total old after + shares s old new ≤ total old before at move
  have remain := total_mono new h.budget
  rw [total_add,total_add,total_const] at remain
  change total new after + shares s new old + shares s new new ≤
     73972*d*size*new.length at remain
  have few := total_mono new h.few
  rw [total_scale,total_const] at few
  have ch : 20*d*total new (fun i => count old (exc i)) ≤ 11926*d*size*new.length := by
    calc
      _ = (2*d)*(10*total new (fun i => count old (exc i))) := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm 2 d 10]
      _ ≤ (2*d)*(5963*size*new.length) := Nat.mul_le_mul_left _ few
      _ = _ := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm 2 d 5963]
  have combine : 85898*d*size*new.length = 73972*d*size*new.length + 11926*d*size*new.length := by
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  unfold cost
  rw [edges_append, total_append,Nat.mul_add,Nat.mul_add,combine]
  omega

theorem total_sub {u v : List α} (h : u.Sublist v) (f : α → Nat) :
    total u f ≤ total v f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons i _ ih => rw [total_cons]; omega
  | cons_cons i _ ih => rw [total_cons,total_cons]; omega

/-- All of the accounting conditions restrict from the full admission
to the old and new parts of any induced subfamily. -/
theorem Admission.restrict {R : α → Rect} {old new o n : List α} {d size : Nat}
    {s : α → α → Nat} {before after : α → Nat}
    (h : Admission R old new d size s before after)
    (hold : o.Sublist old) (hnew : n.Sublist new) :
    Admission R o n d size s before after where
  internal i hi j hj := h.internal i (hnew.subset hi) j (hnew.subset hj)
  mixed i hi j hj := h.mixed i (hnew.subset hi) j (hold.subset hj)
  transfer j hj :=
    Nat.le_trans (Nat.add_le_add_left (total_sub hnew (s j)) _) (h.transfer j (hold.subset hj))
  budget i hi :=
    Nat.le_trans (Nat.add_le_add
      (Nat.add_le_add_left (total_sub hold (s i)) _) (total_sub hnew (s i)))
      (h.budget i (hnew.subset hi))
  few i hi := Nat.le_trans (Nat.mul_le_mul_left 10 (count_sub hold _)) (h.few i (hnew.subset hi))

/-- An integer form of the invariant at depth t for a node of length size.
The common unit is 1/(20d) of an edge. Multiplication by k^t clears
the denominators introduced by previous bisections. -/
def Invariant (R : α → Rect) (l : List α) (d size k t : Nat) (b : α → Nat) : Prop :=
  ∀ u : List α, u.Sublist l →
    k^t*cost R u d b ≤ 85898*d*size*(k+2)^t*u.length

theorem initial (R : α → Rect) (d size k : Nat) (b : α → Nat) :
    Invariant R [] d size k 0 b := by
  intro u hu
  have h := hu.length_le
  have he : u = [] := by simpa using h
  rw [he]
  simp [cost,edges]

theorem admit_starters {R : α → Rect} {old new : List α} {d size k t : Nat}
    {s : α → α → Nat} {before after : α → Nat}
    (h : Admission R old new d size s before after)
    (inv : Invariant R old d size k t before) :
    Invariant R (new++old) d size k t after := by
  intro u hu
  obtain ⟨n,o,rfl,hn,ho⟩ := List.sublist_append_iff.mp hu
  have paid := admission (h.restrict ho hn)
  have step := Nat.mul_le_mul_left (k^t) paid
  rw [Nat.mul_add] at step
  have hnew : k^t*(85898*d*size*n.length) ≤ 85898*d*size*(k+2)^t*n.length := by
    calc
      _ = 85898*d*size*k^t*n.length := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t))
  rw [List.length_append,Nat.mul_add]
  exact Nat.le_trans step (by rw [Nat.add_comm]; exact Nat.add_le_add hnew (inv o ho))

/-- One child estimate of the two-cost partition lemma in the paper.
The factors 2k and k+2 encode exactly (1/2 + 1/k). -/
def ChildEstimate (R : α → Rect) (l : List α) (d parentSize k t : Nat) (b : α → Nat) : Prop :=
  ∀ u : List α, u.Sublist l →
    (2*k)*(k^t*cost R u d b) ≤ (k+2)*(85898*d*parentSize*(k+2)^t*u.length)

theorem pass_to_child {R : α → Rect} {l : List α} {d size k t : Nat}
    {b : α → Nat} (child : ChildEstimate R l d (2*size) k t b) :
    Invariant R l d size k (t+1) b := by
  intro u hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    _ = (2*k)*(k^t*cost R u d b) := by ac_rfl
    _ ≤ _ := child u hu
    _ = _ := by ac_rfl

/-- A final leaf may still have a nonnegative future cost in the inequality.
Dropping it only weakens the bound. -/
theorem leaf_of_invariant {R : α → Rect} {l : List α} {d k h : Nat}
    {b : α → Nat} (hd : 0 < d) (hk : k = 100000*(h+1)) (inv : Invariant R l d 1 k h b) :
    ∀ u : List α, u.Sublist l → u ≠ [] → degreeSum R u < 8590*u.length := by
  intro u hu he
  apply leaf_density he hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*d by omega)
  have little : k^h*(20*d*edges R u) ≤ k^h*cost R u d b :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc
    _ = k^h*(20*d*edges R u) := by
      rw [← Nat.mul_assoc (2*d),← Nat.mul_assoc (2*d),Nat.mul_right_comm 2 d 10, show 2*10 = 20 from rfl]
      ac_rfl
    _ ≤ _ := Nat.le_trans little (inv u hu)
    _ = _ := by
      rw [Nat.mul_one, ← Nat.mul_assoc (2*d),← Nat.mul_assoc (2*d),Nat.mul_right_comm 2 d 42949]

/-! ## Linking geometric half-units to admission -/

/-- Within one node all pairs involving starters and another old, new,
or descendant index have overlapping starting windows. Count the
untrimmed geometric allowance there, suppressing the diagonal. -/
noncomputable def localHalf (P : α → Geometry.Placed) (i j : α) : Nat := by
  classical
  exact if i = j then 0 else Geometry.halfCost (P i) (P j)

noncomputable def localShare (P : α → Geometry.Placed) (i j : α) : Nat :=
  10*localHalf P i j

noncomputable def pending (P : α → Geometry.Placed) (l : List α) (i : α) : Nat :=
  total l (localShare P i)

/-- An explicit version of admission using the geometric corner, mark and
arrow allowances. The only numerical charge hypothesis is the row bound
in half-edge units, 5 times the allowance at most 36986 times the scale.
Its list consists of strict descendants, earlier arrivals and the actual
starters that were admitted. -/
theorem geometric_admission {P : α → Geometry.Placed} {old starters new below : List α}
    {size : Nat} (sub : new.Sublist starters)
    (here : ∀ i ∈ new, (P i).size = size)
    (prior : ∀ j ∈ old, size < (P j).size)
    (ties : ∀ i ∈ new, ∀ j ∈ new, i ≠ j → Geometry.OrderAtTie (P i) (P j))
    (row : ∀ i ∈ new, 5*total (below++old++new) (localHalf P i) ≤ 36986*size)
    (few : ∀ i ∈ new,
      10*count old (fun j => Encloses (P j).rect (P i).rect) ≤ 5963*size) :
    Admission (fun i => (P i).rect) old new 1 size (localShare P)
      (pending P (starters++below)) (pending P below) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, few⟩
  · intro i hi j hj edge
    have eq := (here i hi).trans (here j hj).symm
    have paid := Geometry.equalPaid edge.2 eq (ties i hi j hj edge.1)
    unfold localShare localHalf
    simp only [if_neg edge.1,if_neg (Ne.symm edge.1)]
    omega
  · intro i hi j hj edge non
    have lt : (P i).size < (P j).size := by rw [here i hi]; exact prior j hj
    have paid := Geometry.largerPaid (S:=P j) (T:=P i) (edge_symm edge).2 lt non
    unfold localShare localHalf
    simp only [if_neg edge.1,if_neg (Ne.symm edge.1)]
    omega
  · intro j _
    unfold pending
    rw [total_append, Nat.add_comm]
    exact Nat.add_le_add_right (total_sub sub (localShare P j)) _
  · intro i hi
    have pay : total (below++old++new) (localShare P i) ≤ 73972*1*size := by
      unfold localShare
      rw [total_scale]
      have := row i hi
      omega
    rw [total_append,total_append] at pay
    exact pay

theorem geometric_starters {P : α → Geometry.Placed} {old starters new below : List α}
    {size k t : Nat} (sub : new.Sublist starters)
    (here : ∀ i ∈ new, (P i).size = size)
    (prior : ∀ j ∈ old, size < (P j).size)
    (ties : ∀ i ∈ new, ∀ j ∈ new, i ≠ j → Geometry.OrderAtTie (P i) (P j))
    (row : ∀ i ∈ new, 5*total (below++old++new) (localHalf P i) ≤ 36986*size)
    (few : ∀ i ∈ new,
      10*count old (fun j => Encloses (P j).rect (P i).rect) ≤ 5963*size)
    (inv : Invariant (fun i => (P i).rect) old 1 size k t (pending P (starters++below))) :
    Invariant (fun i => (P i).rect) (new++old) 1 size k t (pending P below) :=
  admit_starters (geometric_admission sub here prior ties row few) inv

private theorem restrict_select {t l : List α} {p : α → Prop}
    (st : t.Sublist l) (subset : ∀ i ∈ t, p i) : t.Sublist (select l p) := by
  classical
  let f := fun i => decide (p i)
  have keep : t.filter f = t := List.filter_eq_self.mpr (by simpa [f] using subset)
  have aux := st.filter f
  rw [keep] at aux
  exact aux

/-- The precise all-subsets invariant on every leaf supplies the last
field of a round. Thus a leaf certificate need not give a deletion order,
a degree bound or a coloring. -/
theorem slots_of_invariants {R : α → Rect} {l : List α} {delay : α → Prop}
    {slot : α → Nat} {d k h : Nat} (hd : 0 < d) (hk : k = 100000*(h+1))
    (inv : ∀ s, ∃ b, Invariant R (select l (fun i => ¬delay i ∧ slot i = s)) d 1 k h b) :
    ∀ s, ∀ t : List α, t.Sublist l → t ≠ [] →
      (∀ i ∈ t, ¬delay i ∧ slot i = s) → degreeSum R t < 8590*t.length := by
  classical
  intro s t st ne subset
  obtain ⟨b,hb⟩ := inv s
  apply leaf_of_invariant hd hk hb t _ ne
  exact restrict_select st subset

end ColoringRectangles.Ordinary
