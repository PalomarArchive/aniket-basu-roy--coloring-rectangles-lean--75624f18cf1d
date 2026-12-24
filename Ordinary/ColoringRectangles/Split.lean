module

public import ColoringRectangles.Ordinary

@[expose] public section

/-!
# A two-cost split from positive vertex weights

Use integer charges in units of 1/(20d) of an edge as in Ordinary.
An additional common denominator D represents the split across an edge.
The transfer to the two children is existential, with no runtime claim.
-/

namespace ColoringRectangles.Split

open Layer Ordinary

variable {α β : Type}

private theorem minimize {γ : Type} (score : γ → Nat) (seed : γ) :
    ∃ x, ∀ y, score x ≤ score y := by
  suffices ∀ n, ∀ a : γ, score a ≤ n → ∃ x, ∀ y, score x ≤ score y from
    this (score seed) seed (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha
    by_cases had : ∃ y, score y < score a
    · obtain ⟨b,hb⟩ := had
      exact ih (score b) (Nat.lt_of_lt_of_le hb ha) b (Nat.le_refl _)
    · exact ⟨a, fun y => Nat.le_of_not_gt (fun h => had ⟨y,h⟩)⟩

private theorem perm_sum {l m : List Nat} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

private theorem perm_total {l m : List α} (h : l.Perm m) (f : α → Nat) :
    total l f = total m f := perm_sum (h.map f)

private theorem congr_total (l : List α) {f g : α → Nat} (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g :=
  Nat.le_antisymm (total_mono _ (fun i hi => Nat.le_of_eq (h i hi)))
    (total_mono _ (fun i hi => Nat.le_of_eq (h i hi).symm))

/-- The positive price of i corresponds to the reciprocal of the proof's
positive weight p_i. On an edge the half shares satisfy price_i q_ij =
price_j q_ji. The inequality allows surplus payment. The bound H/E is in
integer cost units, including any desired slack in the vertex load. -/
structure Prices (R : α → Rect) (l : List α) (d E H : Nat) (b : α → Nat) where
  D : Nat
  q : α → α → Nat
  price : α → Nat
  pos : 0 < D
  positive : ∀ i ∈ l, 0 < price i
  diag : ∀ i, q i i = 0
  covers : ∀ i ∈ l, ∀ j ∈ l, Edge R i j → D*(20*d) ≤ q i j + q j i
  symmetric : ∀ i j, price i * q i j = price j * q j i
  bound : ∀ i ∈ l, E*(D*b i + total l (q i)) ≤ H*D

namespace Prices

variable {R : α → Rect} {l : List α} {d E H : Nat} {b : α → Nat}
  (p : Prices R l d E H b)

def inside (col : α → Bool) (i j : α) : Nat :=
  if col i = col j then p.q i j else 0

def load (u : List α) (c : Bool → α → Nat) (col : α → Bool) (i : α) :=
  p.D*c (col i) i + total u (p.inside col i)

def score (u : List α) (c : Bool → α → Nat) (col : α → Bool) :=
  total u fun i => p.price i * (2*(p.D*c (col i) i) + total u (p.inside col i))

theorem score_perm {u v : List α} (c : Bool → α → Nat) (col : α → Bool) (h : u.Perm v) :
    p.score u c col = p.score v c col := by
  unfold score
  rw [perm_total h]
  apply congr_total
  intro i _
  rw [perm_total h]

theorem score_tail {u : List α} (c : Bool → α → Nat) {col col' : α → Bool}
    (agree : ∀ i ∈ u, col i = col' i) : p.score u c col = p.score u c col' := by
  unfold score
  apply congr_total
  intro i hi
  have eq : total u (p.inside col i) = total u (p.inside col' i) := by
    apply congr_total
    intro j hj
    simp only [inside, agree i hi, agree j hj]
  rw [eq, agree i hi]

theorem inside_symm (col : α → Bool) (i j : α) :
    p.price i * p.inside col i j = p.price j * p.inside col j i := by
  by_cases h : col i = col j
  · simp only [inside, if_pos h, if_pos h.symm, p.symmetric i j]
  · simp only [inside, if_neg h, if_neg (Ne.symm h), Nat.mul_zero]

theorem score_cons (a : α) (u : List α) (c : Bool → α → Nat) (col : α → Bool) :
    p.score (a::u) c col = p.score u c col + 2*(p.price a * p.load (a::u) c col a) := by
  have extra :
      total u (fun i => p.price i * (2*(p.D*c (col i) i) + total (a::u) (p.inside col i))) =
      p.score u c col + p.price a * total u (p.inside col a) := by
    unfold score
    rw [← total_scale,← total_add]
    apply congr_total
    intro i _
    rw [total_cons,← p.inside_symm col i a]
    rw [← Nat.mul_add]
    ac_rfl
  unfold score
  rw [total_cons, extra]
  have diag : p.inside col a a = 0 := by simp [inside,p.diag a]
  unfold load
  rw [total_cons,diag,Nat.zero_add]
  rw [Nat.mul_add, Nat.mul_add (p.price a), Nat.mul_left_comm (p.price a) 2]
  unfold score
  omega

/-- At a minimizer of the score, a single flip cannot decrease the
vertex load. The two loads sum to the full incident cost and both
vertex costs, so the chosen load is at most half this total. -/
theorem minimizer_bound (c : Bool → α → Nat) (costs : ∀ i, c false i + c true i = b i)
    (nodup : l.Nodup) (col : α → Bool) (best : ∀ col', p.score l c col ≤ p.score l c col')
    (a : α) (ha : a ∈ l) : 2*E*p.load l c col a ≤ H*p.D := by
  classical
  let tail := l.erase a
  let alt := fun i => if i = a then !(col i) else col i
  have pm : l.Perm (a::tail) := List.perm_cons_erase ha
  have agree : ∀ i ∈ tail, col i = alt i := by
    intro i hi
    have ne : i ≠ a := by
      intro eq
      subst i
      exact nodup.not_mem_erase hi
    simp [alt,ne]
  have cmp := best alt
  rw [p.score_perm c col pm, p.score_perm c alt pm, p.score_cons, p.score_cons,
    p.score_tail c agree] at cmp
  have chosen : p.load (a::tail) c col a ≤ p.load (a::tail) c alt a := by
    apply Nat.le_of_mul_le_mul_left _ (p.positive a ha)
    omega
  have combo : p.load (a::tail) c col a + p.load (a::tail) c alt a =
      p.D*b a + total l (p.q a) := by
    have aa : alt a = !(col a) := by simp [alt]
    have both : c (col a) a + c (alt a) a = b a := by
      rw [aa]
      cases col a
      · exact costs _
      · rw [Nat.add_comm]; exact costs _
    have pair : total (a::tail) (p.inside col a) + total (a::tail) (p.inside alt a)
        = total l (p.q a) := by
      rw [← total_add,perm_total pm (p.q a)]
      apply congr_total
      intro j hj
      rcases List.mem_cons.mp hj with ha'|ht
      · subst j; simp [inside, p.diag a]
      · unfold inside
        rw [aa, ← agree j ht]
        cases col a <;> cases col j <;> simp
    unfold load
    rw [← pair, ← both, Nat.mul_add]
    ac_rfl
  have le : 2*p.load (a::tail) c col a ≤ p.D*b a + total l (p.q a) := by omega
  have bound := Nat.le_trans (Nat.mul_le_mul_left E le) (p.bound a ha)
  have eq : p.load l c col a = p.load (a::tail) c col a := by
    unfold load
    rw [perm_total pm]
  rw [eq, Nat.mul_comm 2 E,Nat.mul_assoc]
  exact bound

theorem pays_edges {t : List α} (sub : t.Sublist l) (c : Bool → α → Nat)
    (col : α → Bool) (s : Bool) (mono : ∀ i ∈ t, col i = s) :
    p.D*cost R t d (c s) ≤ total t (p.load l c col) := by
  have paid : ∀ i ∈ t, ∀ j ∈ t, Edge R i j →
      p.D*(20*d) ≤ p.inside col i j + p.inside col j i := by
    intro i hi j hj edge
    simp only [inside,mono i hi,mono j hj,if_true]
    exact p.covers i (sub.subset hi) j (sub.subset hj) edge
  have enough := internal_payment R (p.inside col) (p.D*(20*d)) t paid
  have charge : total t (fun i => p.D*c s i + total t (p.inside col i)) ≤
      total t (p.load l c col) := by
    apply total_mono
    intro i hi
    unfold load
    rw [mono i hi]
    exact Nat.add_le_add_left (total_sub sub _) _
  rw [total_add,total_scale] at charge
  unfold cost
  rw [Nat.mul_add,← Nat.mul_assoc]
  unfold shares at enough
  omega

/-- The selected colors give the fractional density bound simultaneously
for every induced subfamily of either child. -/
theorem partition (p : Prices R l d E H b) (c : Bool → α → Nat)
    (costs : ∀ i, c false i + c true i = b i) (nodup : l.Nodup) :
    ∃ col : α → Bool, ∀ s : Bool, ∀ t : List α, t.Sublist l →
      (∀ i ∈ t, col i = s) → 2*E*cost R t d (c s) ≤ H*t.length := by
  obtain ⟨col,best⟩ := minimize (p.score l c) (fun _ => false)
  refine ⟨col, ?_⟩
  intro s t sub hmono
  have bound := total_mono t (fun i hi =>
    p.minimizer_bound c costs nodup col best i (sub.subset hi))
  rw [total_scale,total_const] at bound
  apply Nat.le_of_mul_le_mul_left _ p.pos
  calc
    _ = 2*E*(p.D*cost R t d (c s)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (p.pays_edges sub c col s hmono)
    _ ≤ _ := bound
    _ = _ := by ac_rfl

end Prices

/-- A split at a node of size 2m, followed by the budget transfer to each
child. The numerator and denominator in Prices allow the full slack of
the partition lemma. -/
theorem children {R : α → Rect} {l : List α} {d m k t : Nat}
    (c : Bool → α → Nat) (nodup : l.Nodup)
    (p : Prices R l d (k*k^t) ((k+2)*(85898*d*(2*m)*(k+2)^t))
      (fun i => c false i + c true i)) :
    ∃ col : α → Bool, ∀ s, Invariant R (select l (fun i => col i = s)) d m k (t+1) (c s) := by
  obtain ⟨col, all⟩ := p.partition c (fun _ => rfl) nodup
  refine ⟨col,?_⟩
  intro s
  apply pass_to_child
  intro u hu
  have hsub := hu.trans (select_sub : (select l (fun i => col i = s)).Sublist l)
  have bound := all s u hsub (fun _ hi => (mem_select.mp (hu.subset hi)).2)
  calc
    _ = 2*(k*k^t)*cost R u d (c s) := by ac_rfl
    _ ≤ _ := bound
    _ = _ := by ac_rfl

/-! ## Clearing the denominators of an ordinary vertex price vector -/

def product (f : α → Nat) : List α → Nat
  | [] => 1
  | a :: l => f a * product f l

private theorem positive_product {f : α → Nat} {l : List α}
    (hf : ∀ i ∈ l, 0 < f i) : 0 < product f l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i t ih =>
    rw [product]
    exact Nat.mul_pos (hf _ (.head _)) (ih (fun _ hi => hf _ (.tail _ hi)))

private theorem divides_product {d : Nat} (f : α → Nat) {l : List α} {i : α}
    (hi : i ∈ l) (h : d ∣ f i) : d ∣ product f l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rw [product]
    rcases List.mem_cons.mp hi with eq|ht
    · subst a; exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_mul_left _ _)

/-- D = product of all price sums z_i + z_j on the list. -/
def denominator (z : α → Nat) (l : List α) :=
  product (fun i => product (fun j => z i + z j) l) l

theorem denominator_pos {z : α → Nat} {l : List α} (pos : ∀ i ∈ l, 0 < z i) :
    0 < denominator z l := by
  apply positive_product
  intro i hi
  apply positive_product
  intro j _
  have := pos i hi
  omega

theorem divides_denominator (z : α → Nat) {l : List α} {i j : α} (hi : i ∈ l) (hj : j ∈ l) :
    z i + z j ∣ denominator z l :=
  divides_product _ hi (divides_product _ hj (Nat.dvd_refl _))

/-- On an edge i,j, pay 20d times z_j/(z_i+z_j) at i in units of 1/D.
For p_i = 1/z_i this is the paper's p_i/(p_i+p_j) share. -/
noncomputable def fee (R : α → Rect) (d D : Nat) (z : α → Nat) (i j : α) : Nat := by
  classical
  exact if Edge R i j then D / (z i + z j) * (20*d) * z j else 0

theorem fee_pair {R : α → Rect} {l : List α} {i j : α} (hi : i ∈ l) (hj : j ∈ l)
    (he : Edge R i j) (d : Nat) (z : α → Nat) :
    fee R d (denominator z l) z i j + fee R d (denominator z l) z j i =
      denominator z l * (20*d) := by
  classical
  unfold fee
  rw [if_pos he, if_pos (edge_symm he), Nat.add_comm (z j) (z i), ← Nat.mul_add,
      Nat.add_comm (z j) (z i), Nat.mul_right_comm, Nat.div_mul_cancel (divides_denominator z hi hj)]

theorem balanced (R : α → Rect) (d D : Nat) (z : α → Nat) (i j : α) :
    z i * fee R d D z i j = z j * fee R d D z j i := by
  classical
  unfold fee
  by_cases he : Edge R i j
  · rw [if_pos he, if_pos (edge_symm he), Nat.add_comm (z j) (z i)]
    ac_rfl
  · rw [if_neg he, if_neg (fun he' => he (edge_symm he')), Nat.mul_zero, Nat.mul_zero]

/-- A single condition on the positive integer vector z. It expresses
b_i + 20d sum_{j adjacent to i} z_j/(z_i+z_j) ≤ H/E without division
rounding. Every rational positive price vector scales to integers. -/
def Within (R : α → Rect) (l : List α) (d E H : Nat) (b z : α → Nat) : Prop :=
  ∀ i ∈ l, E * (denominator z l * b i + total l (fee R d (denominator z l) z i)) ≤
    H * denominator z l

noncomputable def of_vector {R : α → Rect} {l : List α} {d E H : Nat} {b z : α → Nat}
    (pos : ∀ i ∈ l, 0 < z i) (bound : Within R l d E H b z) : Prices R l d E H b where
  D := denominator z l
  price := z
  q := fee R d (denominator z l) z
  pos := denominator_pos pos
  positive := pos
  diag i := by
    classical
    unfold fee
    exact if_neg (fun he => he.1 rfl)
  covers i hi j hj he := Nat.le_of_eq (fee_pair hi hj he _ _).symm
  symmetric := balanced _ _ _ _
  bound := bound

/-- The two colors designating children are selected in the proof.
Only positive prices and their individual load upper bounds are supplied. -/
theorem children_of_vector {R : α → Rect} {l : List α} {d m k t : Nat}
    (c : Bool → α → Nat) (nodup : l.Nodup) (z : α → Nat) (pos : ∀ i ∈ l, 0 < z i)
    (bound : Within R l d (k*k^t) ((k+2)*(85898*d*(2*m)*(k+2)^t))
      (fun i => c false i + c true i) z) :
    ∃ col : α → Bool, ∀ s, Invariant R (select l (fun i => col i = s)) d m k (t+1) (c s) :=
  children c nodup (of_vector pos bound)

end ColoringRectangles.Split
