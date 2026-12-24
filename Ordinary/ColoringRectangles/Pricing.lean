module

public import ColoringRectangles.Split

@[expose] public section

/-!
# Positive prices by a discrete potential

Take base q = (M+1)/M. The integer potential for an edge with ranks x,y
is M min(x,y) plus a bounded prefix sum of floor(M/(1+q^i)) for
0 ≤ i < |x-y|. Its one-sided increment approximates the desired logistic
edge payment from below with additive error at most one. The parent
invariant on positive superlevel sets bounds total profit from above.
A maximizing rank vector gives strictly positive integer vertex prices.

This proof is existential. It does not use real logarithms, limits, or
an unbounded search inside the kernel.
-/
namespace ColoringRectangles.Pricing
open Layer Ordinary Split

def floorShare (M n : Nat) := M*M^n / (M^n + (M+1)^n)

theorem denomPositive (M n : Nat) : 0 < M^n + (M+1)^n :=
  Nat.add_pos_right _ (Nat.pow_pos (Nat.succ_pos M))

theorem floor_le (M n : Nat) :
    floorShare M n * (M^n + (M+1)^n) ≤ M*M^n := Nat.div_mul_le_self _ _

theorem floor_bound (M n : Nat) : floorShare M n ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (denomPositive M n)
  exact Nat.le_trans (floor_le M n) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem floor_hi (M n : Nat) :
    M*M^n ≤ (floorShare M n + 1)*(M^n + (M+1)^n) :=
  Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (denomPositive M n)).mp (Nat.lt_succ_self _))

theorem bern (M n : Nat) : (M+n)*M^n ≤ M*(M+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (M+1) ih |> (fun h => by
      rw [Nat.mul_assoc M] at h; exact h))
    calc
      _ = ((M+n+1)*M)*M^n := by rw [Nat.add_assoc M n 1]; ac_rfl
      _ ≤ ((M+n)*(M+1))*M^n := Nat.mul_le_mul_right _ (by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
      _ = _ := by ac_rfl

theorem floor_zero {M : Nat} (hm : 0 < M) {n : Nat} (hn : M*M ≤ n) :
    floorShare M n = 0 := by
  have le : M*(M*M^n) ≤ M*(M+1)^n := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : M*M ≤ M+n)) (bern M n)
  have h := Nat.le_of_mul_le_mul_left le hm
  have : 0 < M^n := Nat.pow_pos hm
  exact Nat.div_eq_of_lt (by omega)

def pref (M : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref M n + floorShare M n

theorem pref_bound {M : Nat} (hm : 0 < M) (n : Nat) :
    pref M n ≤ M*(min n (M*M)) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref]
    by_cases h : M*M ≤ n
    · rw [floor_zero hm h,Nat.add_zero,Nat.min_eq_right (by omega)]
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
    · rw [Nat.min_eq_left (by omega : n+1 ≤ M*M),Nat.mul_succ]
      rw [Nat.min_eq_left (by omega : n ≤ M*M)] at ih
      exact Nat.add_le_add ih (floor_bound M n)

def gain (M x y : Nat) := M*min x y + pref M (x-y) + pref M (y-x)

def inc (M x y : Nat) :=
  if y ≤ x then floorShare M (x-y) else M - floorShare M (y-x-1)

theorem gain_symm (M x y : Nat) : gain M x y = gain M y x := by
  unfold gain; rw [Nat.min_comm]; omega

theorem gain_bound {M : Nat} (hm : 0 < M) (x y : Nat) :
    gain M x y ≤ M*min x y + 2*(M*(M*M)) := by
  have h : ∀ n, pref M n ≤ M*(M*M) := fun n =>
    Nat.le_trans (pref_bound hm n) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  have := h (x-y)
  have := h (y-x)
  unfold gain
  omega

theorem gain_inc (M x y : Nat) :
    gain M (x+1) y = gain M x y + inc M x y := by
  unfold gain inc
  by_cases h : y ≤ x
  · rw [if_pos h,Nat.min_eq_right (by omega),Nat.min_eq_right h,
      show x+1-y = x-y+1 by omega, pref, show y-(x+1) = y-x by omega]
    omega
  · rw [if_neg h,Nat.min_eq_left (by omega : x+1 ≤ y),Nat.min_eq_left (by omega : x ≤ y),
      Nat.mul_succ, show x+1-y = x-y by omega, show y-(x+1) = y-x-1 by omega]
    have he : pref M (y-x) = pref M (y-x-1) + floorShare M (y-x-1) := by
      rw [← pref, show (y-x-1).succ=y-x by omega]
    rw [he]
    have := floor_bound M (y-x-1)
    omega

def ticket (M N x : Nat) := (M+1)^x * M^(N-x)

theorem ticket_legal {M : Nat} (hm : 0 < M) (N x : Nat) :
    0 < ticket M N x := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm)

private theorem prices_ordered (M N x y : Nat) (lo : x ≤ y) (hi : y ≤ N) :
    ∃ a, ticket M N x = a*M^(y-x) ∧ ticket M N y = a*(M+1)^(y-x) := by
  refine ⟨(M+1)^x * M^(N-y),?_,?_⟩
  · unfold ticket
    rw [show N-x=N-y+(y-x) by omega,Nat.pow_add,Nat.mul_assoc]
  · unfold ticket
    rw [Nat.mul_right_comm, ← Nat.pow_add,Nat.add_sub_of_le lo]

private theorem floor_sharp (M n : Nat) :
    floorShare M n * (M^n*M + (M+1)^n*(M+1)) ≤ M*(M^n*M) + (M+1)^n*(M+1) := by
  have h := Nat.mul_le_mul_right M (floor_le M n)
  have h' := Nat.mul_le_mul_right ((M+1)^n) (floor_bound M n)
  calc
    _ = floorShare M n * (M^n + (M+1)^n)*M + floorShare M n * (M+1)^n := by
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
    _ ≤ M*M^n*M + M*(M+1)^n := Nat.add_le_add h h'
    _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_succ, Nat.mul_comm M ((M+1)^n)]; omega

theorem ticket_inc (M N x y : Nat) (hi : x ≤ N) (hj : y ≤ N) :
    M*ticket M N y ≤ (inc M x y + 1)*(ticket M N x + ticket M N y) := by
  unfold inc
  by_cases h : y ≤ x
  · obtain ⟨a,h1,h2⟩ := prices_ordered M N y x h hi
    rw [if_pos h,h1,h2,Nat.add_comm (a*(M+1)^(x-y)), ← Nat.mul_add]
    rw [Nat.mul_left_comm M a, Nat.mul_left_comm _ a (_ + _)]
    exact Nat.mul_le_mul_left _ (floor_hi M (x-y))
  · obtain ⟨a,h1,h2⟩ := prices_ordered M N x y (by omega) hj
    let n := y-x-1
    have step : y-x = n+1 := by unfold n; omega
    rw [if_neg h,h1,h2, ← Nat.mul_add, Nat.mul_left_comm M a, Nat.mul_left_comm _ a (_ + _)]
    apply Nat.mul_le_mul_left
    change M*(M+1)^(y-x) ≤ (M-floorShare M n+1)*(M^(y-x)+(M+1)^(y-x))
    rw [step, Nat.pow_succ, Nat.pow_succ, Nat.add_mul, Nat.sub_mul,
      Nat.one_mul, Nat.mul_add M]
    have hs := floor_sharp M n
    omega

variable {α : Type}

private theorem eqsum (l : List α) {f g : α → Nat} (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g :=
  Nat.le_antisymm (total_mono _ (fun i hi => Nat.le_of_eq (h i hi)))
    (total_mono _ (fun i hi => Nat.le_of_eq (h i hi).symm))

private theorem reorder {l m : List α} (h : l.Perm m) (f : α → Nat) :
    total l f = total m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

def pairs (f : α → α → Nat) : List α → Nat
  | [] => 0
  | a::l => total l (f a) + pairs f l

private theorem pair_perm {l m : List α} (h : l.Perm m)
    {f : α → α → Nat} (sym : ∀ i j, f i j = f j i) : pairs f l = pairs f m := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [pairs,pairs,reorder h,ih]
  | swap a b l =>
    simp only [pairs,total_cons]
    rw [sym a b]
    omega
  | trans _ _ i j => exact i.trans j

private theorem pair_eq (l : List α) {f g : α → α → Nat}
    (h : ∀ i ∈ l, ∀ j ∈ l, f i j = g i j) : pairs f l = pairs g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairs, pairs, eqsum l (f:=f a) (g:=g a) (fun j hj => h a (.head _) j (.tail _ hj)),
      ih (fun _ hi _ hj => h _ (.tail _ hi) _ (.tail _ hj))]

private theorem pair_add (l : List α) (f g : α → α → Nat) :
    pairs (fun i j => f i j + g i j) l = pairs f l + pairs g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pairs,pairs,pairs,total_add,ih]; omega

private theorem pair_bound (l : List α) {f g : α → α → Nat} {A B : Nat}
    (h : ∀ i j, f i j ≤ A*g i j + B) :
    pairs f l ≤ A*pairs g l + B*(l.length*l.length) := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    have hr := total_mono l (fun i _ => h a i)
    rw [total_add,total_scale,total_const] at hr
    rw [pairs,pairs,List.length_cons,Nat.mul_add A,Nat.succ_mul,Nat.mul_succ l.length,
      Nat.mul_add B,Nat.mul_add B]
    omega

noncomputable def onEdge (R : α → Rect) (i j : α) (n : Nat) : Nat := by
  classical
  exact if Edge R i j then n else 0

noncomputable def minimumEdge (R : α → Rect) (r : α → Nat) (i j : α) :=
  onEdge R i j (min (r i) (r j))

noncomputable def prize (R : α → Rect) (M : Nat) (r : α → Nat) (i j : α) :=
  onEdge R i j (gain M (r i) (r j))

noncomputable def addPrize (R : α → Rect) (M : Nat) (r : α → Nat) (i j : α) :=
  onEdge R i j (inc M (r i) (r j))

theorem prize_symm (R : α → Rect) (M : Nat) (r : α → Nat) (i j : α) :
    prize R M r i j = prize R M r j i := by
  classical
  unfold prize onEdge
  by_cases he : Edge R i j
  · rw [if_pos he, if_pos (edge_symm he),gain_symm]
  · rw [if_neg he, if_neg (fun h => he (edge_symm h))]

open Classical in
private theorem total_select (l : List α) (p : α → Prop) (f : α → Nat) :
    total l (fun i => if p i then f i else 0) = total (select l p) f := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons,ih]
    by_cases h : p a <;> simp [select, h, List.filter_cons]

open Classical in
private theorem pair_select (R : α → Rect) (l : List α) (p : α → Prop) :
    pairs (fun i j => if p i ∧ p j then onEdge R i j 1 else 0) l = edges R (select l p) := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairs,ih]
    by_cases h : p a
    · have hs : select (a::l) p = a::select l p := by simp [select,List.filter_cons,h]
      rw [hs, edges]
      simp only [h,true_and]
      rw [total_select]
      have hc : ∀ t : List α, total t (fun j => onEdge R a j 1) = count t (Edge R a) := by
        intro t
        induction t with
        | nil => rfl
        | cons j t ih =>
          rw [total_cons,ih,count_cons]
          rfl
      rw [hc]
    · have hs : select (a::l) p = select l p := by simp [select,List.filter_cons,h]
      rw [hs]
      simp [h,total_const]

/-- Discrete layer-cake formula. Apply the induced-subfamily assumption
to the positive ranks, subtract one, and repeat. -/
theorem coarea {R : α → Rect} {l : List α} {b : α → Nat} {d E H : Nat}
    (inv : ∀ t : List α, t.Sublist l → E*cost R t d b ≤ H*t.length)
    (N : Nat) (r : α → Nat) (cap : ∀ i ∈ l, r i ≤ N) :
    E*(20*d*pairs (minimumEdge R r) l + total l (fun i => b i*r i)) ≤ H*total l r := by
  classical
  induction N generalizing r with
  | zero =>
    have hzero : pairs (minimumEdge R r) l = 0 := by
      have h := pair_bound l (f:=minimumEdge R (fun _ => 0)) (g:=fun _ _ => 0) (A:=0) (B:=0)
        (by intro i j; simp [minimumEdge, onEdge])
      rw [pair_eq l (g:=minimumEdge R (fun _ => 0)) (by
        intro i hi j hj; simp [minimumEdge,Nat.eq_zero_of_le_zero (cap i hi)])]
      omega
    rw [hzero,eqsum l (g:=fun _ => 0) (by
      intro i hi; simp [Nat.eq_zero_of_le_zero (cap i hi)]),total_const]
    simp
  | succ n ih =>
    let p := fun i => 0 < r i
    let v := fun i => r i - 1
    have prev := ih v (by intro i hi; unfold v; have := cap i hi; omega)
    have now := inv (select l p) select_sub
    have minstep : pairs (minimumEdge R r) l =
        pairs (minimumEdge R v) l + edges R (select l p) := by
      rw [← pair_select, ← pair_add]
      apply pair_eq
      intro i _ j _
      unfold minimumEdge onEdge v p
      split <;> split <;> omega
    have wtstep : ∀ f : α → Nat, total l (fun i => f i*r i) =
        total l (fun i => f i*v i) + total (select l p) f := by
      intro f
      rw [← total_select,← total_add]
      apply eqsum
      intro i _
      by_cases hp : p i
      · rw [if_pos hp,← Nat.mul_succ]
        unfold p at hp
        rw [show (v i).succ = r i by unfold v; omega]
      · rw [if_neg hp]
        unfold p at hp
        simp [v,show r i = 0 by omega]
    have lenstep := wtstep (fun _ => 1)
    simp only [Nat.one_mul, total_const] at lenstep
    change total l r = total l v + (select l p).length at lenstep
    unfold cost at now
    rw [minstep,wtstep b,lenstep]
    simp only [Nat.mul_add] at now prev ⊢
    omega

private theorem cap_total {a : α} {l : List α} (ha : a ∈ l) (r : α → Nat) :
    r a ≤ total l r := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with h|h
    · subst a; omega
    · have := ih h; omega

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

def reserve (M d E H : Nat) (l : List α) (r : α → Nat) :=
  M*(H*total l r) + E*(20*d*(2*(M*(M*M))*(l.length*l.length)))

noncomputable def profit (M d E : Nat) (R : α → Rect) (l : List α) (b r : α → Nat) :=
  E*(20*d*pairs (prize R M r) l + M*total l (fun i => b i*r i))

theorem profit_bound {R : α → Rect} {l : List α} {b : α → Nat} {d E H M : Nat}
    (inv : ∀ t : List α, t.Sublist l → E*cost R t d b ≤ H*t.length) (hm : 0 < M)
    (r : α → Nat) : profit M d E R l b r ≤ reserve M d E H l r := by
  have est := pair_bound l (f:=prize R M r) (g:=minimumEdge R r)
      (A:=M) (B:=2*(M*(M*M))) (by
    intro i j
    unfold prize minimumEdge onEdge
    split
    · exact gain_bound hm _ _
    · omega)
  have area := coarea inv (total l r) r (fun i hi => cap_total hi _)
  unfold profit reserve
  apply Nat.le_trans
    (Nat.mul_le_mul_left E (Nat.add_le_add_right (Nat.mul_le_mul_left (20*d) est) _))
  apply Nat.le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left M area) _)
  rw [Nat.mul_add (20*d),Nat.add_right_comm,Nat.mul_add E,
    Nat.mul_left_comm (20*d) M,← Nat.mul_add M,Nat.mul_left_comm E M]
  exact Nat.le_refl _

private theorem change_total {l : List α} (nd : l.Nodup) {a : α} (ha : a ∈ l)
    {r r' : α → Nat} (incA : r' a = r a+1) (same : ∀ i, i ≠ a → r' i = r i)
    (b : α → Nat) :
    total l (fun i => b i*r' i) = total l (fun i => b i*r i) + b a := by
  classical
  have pm := List.perm_cons_erase ha
  have different : ∀ i ∈ l.erase a, i ≠ a := by
    intro i hi eq
    subst i
    exact nd.not_mem_erase hi
  rw [reorder pm,reorder pm (fun i => b i*r i),total_cons,total_cons,incA,Nat.mul_succ,
      eqsum _ (f:=fun i => b i*r' i) (g:=fun i => b i*r i) (by
        intro i hi; rw [same i (different i hi)])]
  omega

private theorem change_pairs {R : α → Rect} {l : List α} (nd : l.Nodup) {a : α} (ha : a ∈ l)
    {r r' : α → Nat} (incA : r' a = r a+1) (same : ∀ i, i ≠ a → r' i = r i)
    (M : Nat) :
    pairs (prize R M r') l = pairs (prize R M r) l + total l (addPrize R M r a) := by
  classical
  have pm := List.perm_cons_erase ha
  have diff : ∀ i ∈ l.erase a, i ≠ a := by
    intro i hi eq
    subst i
    exact nd.not_mem_erase hi
  have tail : pairs (prize R M r') (l.erase a) = pairs (prize R M r) (l.erase a) := by
    apply pair_eq
    intro i hi j hj
    unfold prize
    rw [same i (diff i hi), same j (diff j hj)]
  have row : total (l.erase a) (prize R M r' a) =
      total (l.erase a) (prize R M r a) + total (l.erase a) (addPrize R M r a) := by
    rw [← total_add]
    apply eqsum
    intro j hj
    unfold prize addPrize onEdge
    rw [incA, same j (diff j hj), gain_inc]
    split <;> omega
  have diag : addPrize R M r a a = 0 := by
    unfold addPrize onEdge
    exact if_neg (fun he => he.1 rfl)
  rw [pair_perm pm (prize_symm R M r'),pair_perm pm (prize_symm R M r),reorder pm,
      pairs,pairs,tail,row,total_cons,diag]
  omega

/-- A vector of natural ranks whose one-sided discrete loads are all
within budget. Boundedness is proved before truncated subtraction. -/
theorem balanced_ranks {R : α → Rect} {l : List α} {b : α → Nat} {d E H M : Nat}
    (inv : ∀ t : List α, t.Sublist l → E*cost R t d b ≤ H*t.length)
    (nd : l.Nodup) (hm : 0 < M) :
    ∃ r : α → Nat, ∀ i ∈ l, E*(M*b i + 20*d*total l (addPrize R M r i)) ≤ M*H := by
  classical
  let score := fun r => reserve M d E H l r - profit M d E R l b r
  obtain ⟨r,best⟩ := minimize score (fun _ => 0)
  refine ⟨r, ?_⟩
  intro i hi
  let s := fun j => if j=i then r j+1 else r j
  have incI : s i = r i+1 := by simp [s]
  have same : ∀ j, j ≠ i → s j = r j := by intro j hn; simp [s,hn]
  have incRes : reserve M d E H l s = reserve M d E H l r + M*H := by
    have len := change_total nd hi incI same (fun _ => 1)
    simp only [Nat.one_mul] at len
    change total l s = total l r + 1 at len
    unfold reserve
    rw [len,Nat.mul_succ,Nat.mul_add M]
    omega
  have incProfit : profit M d E R l b s = profit M d E R l b r +
      E*(M*b i + 20*d*total l (addPrize R M r i)) := by
    unfold profit
    rw [change_pairs (R:=R) nd hi incI same, change_total nd hi incI same b]
    simp only [Nat.mul_add]
    omega
  have newOK := profit_bound inv hm s
  have oldOK := profit_bound inv hm r
  have cmp := best s
  unfold score at cmp
  omega

private theorem fee_upper {R : α → Rect} {l : List α} {i j : α} (hi : i ∈ l) (hj : j ∈ l)
    (r : α → Nat) (M d : Nat) :
    let z := fun a => ticket M (total l r) (r a)
    M*fee R d (denominator z l) z i j ≤
      denominator z l * (20*d) * (addPrize R M r i j + 1) := by
  classical
  intro z
  unfold fee addPrize onEdge
  by_cases he : Edge R i j
  · rw [if_pos he,if_pos he]
    have hi' : M*z j ≤ (inc M (r i) (r j) + 1)*(z i + z j) :=
      ticket_inc M _ _ _ (cap_total hi r) (cap_total hj r)
    let den := denominator z l
    let div := den/(z i + z j)
    have exactdiv : div*(z i+z j) = den := Nat.div_mul_cancel (divides_denominator z hi hj)
    calc
      _ = (div*(20*d))*(M*z j) := by unfold div den; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hi'
      _ = (div*(z i+z j))*(20*d)*(inc M (r i) (r j)+1) := by ac_rfl
      _ = _ := by rw [exactdiv]
  · rw [if_neg he, Nat.mul_zero]
    exact Nat.zero_le _

private theorem scale_load {R : α → Rect} {l : List α} {d E H M : Nat}
    {b r : α → Nat} {i : α} (hi : i ∈ l)
    (load : E*(M*b i + 20*d*total l (addPrize R M r i)) ≤ M*H) :
    let z := fun a => ticket M (total l r) (r a)
    let D := denominator z l
    M*(E*(D*b i + total l (fee R d D z i))) ≤ D*(M*H + E*(20*d*l.length)) := by
  intro z D
  have hfee : M*total l (fee R d D z i) ≤
      D*(20*d)*(total l (addPrize R M r i) + l.length) := by
    have v := total_mono l (fun j hj => fee_upper (R:=R) hi hj r M d)
    rw [total_scale,total_scale,total_add,total_const,Nat.one_mul] at v
    exact v
  rw [Nat.mul_left_comm M E, Nat.mul_add M]
  apply Nat.le_trans (Nat.mul_le_mul_left E (Nat.add_le_add_left hfee _))
  apply Nat.le_trans _ (Nat.mul_le_mul_left D (Nat.add_le_add_right load _))
  rw [Nat.mul_add (D*(20*d)), ← Nat.add_assoc,
      Nat.mul_left_comm M D, Nat.mul_assoc D, Nat.mul_assoc D (20*d),
      ← Nat.mul_add D, ← Nat.mul_add D, Nat.mul_left_comm E D, Nat.mul_add E]
  exact Nat.le_refl _

/-- A positive price vector exists for every positive slack parameter k.
All fractions are interpreted by the common denominator from Split. -/
theorem exists_prices {R : α → Rect} {l : List α} {b : α → Nat} {d E H : Nat}
    (inv : ∀ t : List α, t.Sublist l → E*cost R t d b ≤ H*t.length)
    (nd : l.Nodup) (hh : 0 < H) (k : Nat) :
    ∃ z : α → Nat, (∀ i ∈ l, 0 < z i) ∧ Within R l d (k*E) ((k+2)*H) b z := by
  let M := k*(E*(20*d*l.length))+1
  have hm : 0 < M := by unfold M; omega
  obtain ⟨r,hr⟩ := balanced_ranks inv nd hm
  let z := fun a => ticket M (total l r) (r a)
  let D := denominator z l
  have slack : k*(E*(20*d*l.length)) ≤ 2*(M*H) := by
    have pos := Nat.le_mul_of_pos_right M hh
    change k*(E*(20*d*l.length)) + 1 ≤ M*H at pos
    omega
  refine ⟨z,fun i _ => ticket_legal hm _ _,?_⟩
  intro i hi
  apply Nat.le_of_mul_le_mul_left _ hm
  have scaled := scale_load hi (hr i hi)
  calc
    _ = k*(M*(E*(D*b i + total l (fee R d D z i)))) := by unfold D; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left k scaled
    _ = D*(k*(M*H) + k*(E*(20*d*l.length))) := by
      rw [Nat.mul_left_comm k, Nat.mul_add k]
    _ ≤ D*(k*(M*H) + 2*(M*H)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left slack _)
    _ = _ := by rw [← Nat.add_mul]; ac_rfl

/-- The existential two-cost partition from Section 5 with factor
(1/2+1/k). The parameters E and H encode a parent density H/E in scaled
units. The inherited bound is on every induced subfamily. -/
theorem split {R : α → Rect} {l : List α} {d E H : Nat}
    (c : Bool → α → Nat) (k : Nat) (nd : l.Nodup) (hh : 0 < H)
    (inv : ∀ t : List α, t.Sublist l →
      E*cost R t d (fun i => c false i + c true i) ≤ H*t.length) :
    ∃ col : α → Bool, ∀ s : Bool, ∀ t : List α, t.Sublist l →
      (∀ i ∈ t, col i = s) → 2*(k*E)*cost R t d (c s) ≤ (k+2)*H*t.length := by
  obtain ⟨z,pos,bound⟩ := exists_prices inv nd hh k
  exact (of_vector pos bound).partition c (fun _ => rfl) nd

/-- The exact split needed by the tree traversal. No price or partition
is postulated, and no child inequality is assumed. -/
theorem bisect {R : α → Rect} {l : List α} {d m k t : Nat}
    (c : Bool → α → Nat) (nd : l.Nodup) (hd : 0 < d) (hm : 0 < m)
    (inv : Invariant R l d (2*m) k t (fun i => c false i + c true i)) :
    ∃ col : α → Bool, ∀ s, Invariant R (select l (fun i => col i = s)) d m k (t+1) (c s) := by
  have hh : 0 < 85898*d*(2*m)*(k+2)^t :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (Nat.pow_pos (by omega))
  obtain ⟨z,pos,bound⟩ := exists_prices inv nd hh k
  exact children_of_vector c nd z pos bound

/-- Exact halving, as a purely existential corollary of the finite
integer formulation. Taking k larger than twice the largest scaled
budget eliminates the slack by integrality. This does not give the
polynomial-time guarantee of the paper for exact halving. -/
theorem split_exact {R : α → Rect} {l : List α} {d E H : Nat}
    (c : Bool → α → Nat) (nd : l.Nodup) (hh : 0 < H)
    (inv : ∀ t : List α, t.Sublist l →
      E*cost R t d (fun i => c false i + c true i) ≤ H*t.length) :
    ∃ col : α → Bool, ∀ s : Bool, ∀ t : List α, t.Sublist l →
      (∀ i ∈ t, col i = s) → 2*E*cost R t d (c s) ≤ H*t.length := by
  let k := 2*H*l.length+1
  obtain ⟨col,h⟩ := split c k nd hh inv
  refine ⟨col, ?_⟩
  intro s t ht same
  have upper := h s t ht same
  have lt : 2*H*t.length < k :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ ht.length_le)
  apply Nat.le_of_not_gt
  intro bad
  have lower := Nat.mul_le_mul_left k (Nat.succ_le_of_lt bad)
  rw [Nat.mul_succ, show k*(2*E*cost R t d (c s)) = 2*(k*E)*cost R t d (c s) by ac_rfl] at lower
  rw [Nat.add_mul k 2,Nat.add_mul (k*H) (2*H), Nat.mul_assoc k H] at upper
  omega

/-- With exact halving one can retain the depth-zero version of the
invariant at every level. This is useful for an existential traversal,
because it avoids a growing rational denominator. -/
theorem bisect_exact {R : α → Rect} {l : List α} {d m k : Nat}
    (c : Bool → α → Nat) (nd : l.Nodup) (hd : 0 < d) (hm : 0 < m)
    (inv : Invariant R l d (2*m) k 0 (fun i => c false i + c true i)) :
    ∃ col : α → Bool, ∀ s, Invariant R (select l (fun i => col i = s)) d m k 0 (c s) := by
  have hh : 0 < 85898*d*(2*m)*(k+2)^0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (Nat.pow_pos (by omega))
  obtain ⟨col,all⟩ := split_exact c nd hh inv
  refine ⟨col, ?_⟩
  intro s t st
  have sub := st.trans (select_sub : (select l (fun i => col i = s)).Sublist l)
  have upper := all s t sub (fun i hi => (mem_select.mp (st.subset hi)).2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = 2*k^0*cost R t d (c s) := by ac_rfl
    _ ≤ _ := upper
    _ = _ := by ac_rfl

end ColoringRectangles.Pricing
