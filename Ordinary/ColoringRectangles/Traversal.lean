module

public import ColoringRectangles.Pricing

@[expose] public section

/-!
# Traversal of the allocation tree

The hypotheses refer only to the original placement, the individual
charge estimate, and the density and range of the assigned intervals.
All delay tests, bisections and final slots are produced by the proof.
Coordinates of raw slots have not been translated. The final round
subtracts two from each occupied slot.
-/
namespace ColoringRectangles.Traversal
open Layer Ordinary Geometry

variable {α : Type}

/-- Geometric inputs for one round. The windows are in raw coordinates. -/
structure Data (P : α → Placed) (l : List α) (w : Nat) where
  I : α → Window
  nd : l.Nodup
  size : ∀ i ∈ l, (P i).size = (I i).size
  dyadic : ∀ i ∈ l, ∃ k : Nat, (I i).size = 2^k
  aligned : ∀ i ∈ l, (I i).size ∣ (I i).start
  palette : ∀ i ∈ l, 2 ≤ (I i).start ∧ (I i).start + (I i).size ≤ 2+w
  overlap : ∀ i ∈ l, ∀ j ∈ l, ∀ s, (I i).has s → (I j).has s → Overlap (P i) (P j)
  ties : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (P i).size = (P j).size →
    Overlap (P i) (P j) → OrderAtTie (P i) (P j)
  row : ∀ i ∈ l, ∀ m : List α, m.Nodup → m ⊆ l →
    (∀ j ∈ m, Overlap (P j) (P i)) → 5*total m (localHalf P i) ≤ 36986*(P i).size
  density : ∀ i ∈ l, ∀ x y, (P i).rect.atPoint x y →
    count l (fun j => (P j).rect.atPoint x y ∧ (I j).inside (I i)) ≤ 96*(I i).size

open Classical
variable {P : α → Placed} {l : List α} {w : Nat}

private theorem first (I : Window) : I.has I.start :=
  ⟨Nat.le_refl _,Nat.lt_add_of_pos_right I.pos⟩

theorem bounds {I J : Window} (h : I.inside J) :
    J.start ≤ I.start ∧ I.start+I.size ≤ J.start+J.size := by
  have f := h _ (first I)
  have z := I.pos
  have e := h (I.start+I.size-1) (by unfold Window.has; omega)
  unfold Window.has at f e
  omega

private theorem sz {I J : Window} (h : I.inside J) : I.size ≤ J.size := by
  have := bounds h
  omega

private theorem same {I J : Window} (h : I.inside J) (e : I.size = J.size) : I = J := by
  have b := bounds h
  obtain ⟨_,_,_⟩ := I
  obtain ⟨_,_,_⟩ := J
  simp only [Window.start,Window.size] at b e
  congr 1 <;> omega

private theorem gap {d x y : Nat} (hx : d ∣ x) (hy : d ∣ y) (h : x < y) : x+d ≤ y := by
  have := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub hy hx)
  omega

theorem lam (a : Data P l w) (i : α) (hi : i ∈ l) (j : α) (hj : j ∈ l)
    (e : (a.I i).size ≤ (a.I j).size) (s : Nat)
    (x : (a.I i).has s) (y : (a.I j).has s) : (a.I i).inside (a.I j) := by
  obtain ⟨k,hk⟩ := a.dyadic i hi
  obtain ⟨m,hm⟩ := a.dyadic j hj
  have d : (a.I i).size ∣ (a.I j).size := by
    rw [hk,hm] at e ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e)
  have d' := Nat.dvd_trans d (a.aligned j hj)
  have low := gap (a.aligned i hi) d'
  have high := gap (a.aligned i hi) (Nat.dvd_add d' d)
  intro t ht
  unfold Window.has at x y ht ⊢
  omega

private theorem reorder {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

private theorem totals {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) (f : α → Nat) :
    total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    have hi := sub (List.mem_cons_self (a := i) (l := xs))
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [reorder (List.perm_cons_erase hi) f,total_cons,total_cons]
    apply Nat.add_le_add_left
    apply ih tail
    intro j hj
    have ne : j ≠ i := fun h => out (h ▸ hj)
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))

private theorem lengths {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  simpa [total_const] using totals nd sub (fun _ => 1)

private theorem counts {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys)
    {p q : α → Prop} (imp : ∀ i ∈ xs, p i → q i) : count xs p ≤ count ys q := by
  apply lengths (select_sub.nodup nd)
  intro i hi
  obtain ⟨h,k⟩ := mem_select.mp hi
  exact mem_select.mpr ⟨sub h,imp i h k⟩

private theorem bill (P : α → Placed) (l : List α) (p : α → Prop) (i : α) :
    pending P l i = pending P (select l p) i + pending P (select l fun j => ¬p j) i := by
  unfold pending select
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : p j <;> simp [h,ih,Nat.add_assoc,Nat.add_left_comm]

/-- Input to a subtree, before or after admitting the starters at its root. -/
private structure Site (a : Data P l w) (u : Window) (old rem : List α) (ready : Bool) : Prop where
  ol : old ⊆ l
  rl : rem ⊆ l
  onodup : old.Nodup
  rnodup : rem.Nodup
  oldin : ∀ i ∈ old, u.inside (a.I i)
  remin : ∀ i ∈ rem, (a.I i).inside u
  wider : ready=false → ∀ i ∈ old, u.size < (a.I i).size
  smaller : ready=true → ∀ i ∈ rem, (a.I i).size < u.size
  inv : Invariant (fun i => (P i).rect) old 1 u.size 100000 0 (pending P rem)

/-- In a completed subtree, slots are raw natural coordinates.
Only the previously accepted indices are obliged to survive. -/
structure Fits (a : Data P l w) (u : Window) (old rem : List α)
    (f : α → Option Nat) : Prop where
  keep : ∀ i ∈ old, ∃ s, f i = some s
  active : ∀ i s, f i = some s → i ∈ old ∨ i ∈ rem
  slots : ∀ i s, f i = some s → u.has s ∧ (a.I i).has s
  supp : ∀ i ∈ rem, f i = none → 5963*(a.I i).size ≤
    10*count l (fun j => Encloses (P j).rect (P i).rect ∧ ∃ s, f j=some s ∧ (a.I i).has s)
  leaf : ∀ s, ∀ t : List α, t.Sublist l → t ≠ [] → (∀ i ∈ t, f i=some s) →
    degreeSum (fun i => (P i).rect) t < 8590*t.length

def Finish (a : Data P l w) (u : Window) (old rem : List α) : Prop :=
  ∃ f, Fits a u old rem f

variable {a : Data P l w} {u : Window} {old rem : List α}

/-- Apply the container test at a node. Delayed indices are discharged
here. Their witnesses are accepted indices present before this test. -/
private theorem enter (st : Site a u old rem false)
    (next : ∀ b r, Site a u b r true → Finish a u b r) : Finish a u old rem := by
  let here := fun i => (a.I i).size = u.size
  let starters := select rem here
  let below := select rem fun i => ¬here i
  let few := fun i => 10*count old (fun j => Encloses (P j).rect (P i).rect) ≤ 5963*u.size
  let new := select starters few
  have nr : new ⊆ rem := fun _ h => (mem_select.mp (mem_select.mp h).1).1
  have nl : new ⊆ l := fun _ h => st.rl (nr h)
  have bl : below ⊆ l := fun _ h => st.rl (mem_select.mp h).1
  have exactI (i) (hi : i ∈ new) : a.I i = u :=
    same (st.remin i (nr hi)) (mem_select.mp (mem_select.mp hi).1).2
  have exactP (i) (hi : i ∈ new) : (P i).size = u.size := by rw [a.size i (nl hi),exactI i hi]
  have small (i) (hi : i ∈ below) : (a.I i).size < u.size :=
    Nat.lt_of_le_of_ne (sz (st.remin i (mem_select.mp hi).1)) (mem_select.mp hi).2
  have big := st.wider rfl
  have ndn : new.Nodup := select_sub.nodup (select_sub.nodup st.rnodup)
  have ndb : below.Nodup := select_sub.nodup st.rnodup
  have sep (i) (hi : i ∈ new) (j) (hj : j ∈ old) : i ≠ j := by
    rintro rfl
    have h := big i hj
    rw [exactI i hi] at h
    omega
  have ndbill : (below++old++new).Nodup := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨ndb,st.onodup,?_⟩,ndn,?_⟩
    · intro i hi j hj e
      subst j
      exact Nat.lt_asymm (small i hi) (big i hj)
    · intro i hi j hj e
      subst j
      rcases List.mem_append.mp hi with h|h
      · have h' := small i h
        rw [exactI i hj] at h'
        omega
      · exact sep i hj i h rfl
  have sbill : below++old++new ⊆ l := by
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact (List.mem_append.mp h).elim (fun x => bl x) (fun x => st.ol x)
    · exact nl h


  have cross (i) (hi : i ∈ new) (j) (hj : j ∈ below++old++new) : Overlap (P j) (P i) := by
    apply a.overlap j (sbill hj) i (nl hi) (s := if j ∈ below then (a.I j).start else u.start)
    · split
      · exact first _
      · next h =>
        rcases List.mem_append.mp hj with h'|h'
        · exact st.oldin j ((List.mem_append.mp h').resolve_left h) _ (first _)
        · rw [exactI j h']
          exact first _
    · rw [exactI i hi]
      split
      · next h => exact st.remin j (mem_select.mp h).1 _ (first _)
      · exact first _
  have startInv : Invariant (fun i => (P i).rect) old 1 u.size 100000 0
      (pending P (starters++below)) := by
    have e : pending P rem = pending P (starters++below) := by
      funext i
      rw [bill P rem here i]
      exact (total_append starters below (localShare P i)).symm
    rw [←e]
    exact st.inv
  have inv' : Invariant (fun i => (P i).rect) (new++old) 1 u.size 100000 0
      (pending P below) := by
    refine geometric_starters select_sub exactP ?_ ?_ ?_ (fun i hi => (mem_select.mp hi).2) startInv
    · intro j hj
      rw [a.size j (st.ol hj)]
      exact big j hj
    · intro i hi j hj ne
      apply a.ties i (nl hi) j (nl hj) ne ((exactP i hi).trans (exactP j hj).symm)
      exact cross j hj i (List.mem_append.mpr (.inr hi))
    · intro i hi
      have h := a.row i (nl hi) _ ndbill sbill (cross i hi)
      rw [exactP i hi] at h
      exact h
  have step : Site a u (new++old) below true := by
    refine ⟨?_,bl,List.pairwise_append.mpr ⟨ndn,st.onodup,sep⟩,ndb,?_,
      fun i hi => st.remin i (mem_select.mp hi).1,by simp,fun _ => small,inv'⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun h => nl h) (fun h => st.ol h)
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · rw [exactI i h]
        exact fun _ hs => hs
      · exact st.oldin i h
  obtain ⟨f,ok⟩ := next _ _ step
  refine ⟨f,fun i hi => ok.keep i (List.mem_append.mpr (.inr hi)),?_,ok.slots,?_,ok.leaf⟩
  · intro i s hs
    rcases ok.active i s hs with h|h
    · exact (List.mem_append.mp h).elim (fun h' => .inr (nr h')) .inl
    · exact .inr (mem_select.mp h).1
  · intro i hi hd
    by_cases h : here i
    · have e := same (st.remin i hi) h
      have drop : ¬few i := by
        intro z
        have ni : i ∈ new := mem_select.mpr ⟨mem_select.mpr ⟨hi,h⟩,z⟩
        obtain ⟨s,hs⟩ := ok.keep i (List.mem_append.mpr (.inl ni))
        simp [hd] at hs
      rw [e]
      apply Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le drop))
      apply Nat.mul_le_mul_left
      apply counts st.onodup st.ol
      intro j hj he
      obtain ⟨s,hs⟩ := ok.keep j (List.mem_append.mpr (.inr hj))
      exact ⟨he,s,hs,(ok.slots j s hs).1⟩
    · exact ok.supp i (mem_select.mpr ⟨hi,h⟩) hd


/-- A leaf inherits the degree estimate for any induced subgraph. Its
index list need not be in the same order as the original input. -/
private theorem stop (st : Site a u old rem true) (e : u.size = 1) :
    Finish a u old rem := by
  let f := fun i => if i ∈ old then some u.start else none
  have active (i : α) (s : Nat) (hs : f i=some s) : i ∈ old ∧ s=u.start := by
    by_cases h : i ∈ old
    · exact ⟨h,by simpa [f,h] using hs.symm⟩
    · simp [f,h] at hs
  refine ⟨f,?_,fun i s hs => .inl (active i s hs).1,?_,?_,?_⟩
  · exact fun i hi => ⟨u.start, by simp [f,hi]⟩
  · intro i s hs
    obtain ⟨hi,rfl⟩ := active i s hs
    exact ⟨first u,st.oldin i hi _ (first u)⟩
  · intro i hi _
    have h := st.smaller rfl i hi
    have := (a.I i).pos
    omega
  · intro s t ts ne all
    let r := select old (fun i => i ∈ t)
    have sub : t ⊆ r := fun i hi => mem_select.mpr ⟨(active i s (all i hi)).1,hi⟩
    have ndt := ts.nodup a.nd
    have len : r.length ≤ t.length :=
      lengths (select_sub.nodup st.onodup) (fun _ h => (mem_select.mp h).2)
    have nr : r ≠ [] := by
      intro eq
      have h := lengths ndt sub
      rw [eq,List.length_nil] at h
      exact ne (List.length_eq_zero_iff.mp (by omega))
    have inv := st.inv
    rw [e] at inv
    let R := fun i => (P i).rect
    calc
      degreeSum R t ≤ total t (fun i => count r (Edge R i)) :=
        total_mono t (fun _ _ => counts ndt sub (fun _ _ h => h))
      _ ≤ degreeSum R r := totals ndt sub _
      _ < 8590*r.length := leaf_of_invariant (by decide) (by decide) inv r select_sub nr
      _ ≤ 8590*t.length := Nat.mul_le_mul_left _ len


/-- Merge disjoint subtrees. The split of the previously accepted
indices comes from the partition theorem. The split of future starters
is determined by their windows. -/
private theorem merge (st : Site a u old rem true)
    (p : α → Prop) (col : α → Bool) {v z : Window} (vu : v.inside u) (zu : z.inside u)
    (apart : ∀ s, v.has s → z.has s → False)
    (left : Finish a v (select old fun i => col i=false) (select rem p))
    (right : Finish a z (select old fun i => col i=true) (select rem fun i => ¬p i)) :
    Finish a u old rem := by
  obtain ⟨g,x⟩ := left
  obtain ⟨h,y⟩ := right
  let f := fun i => if g i=none then h i else g i
  have excl (i) (ho : i ∈ old) (hr : i ∈ rem) :=
    Nat.not_lt_of_ge (sz (st.oldin i ho)) (st.smaller rfl i hr)
  have fromL (i s) (hs : g i=some s) : f i=some s := by simp [f,hs]
  have fromR (i s) (hs : h i=some s) : f i=some s := by
    cases e : g i with
    | none => simp [f,e,hs]
    | some t =>
      have a' := x.active i t e
      have b' := y.active i s hs
      simp only [mem_select] at a' b'
      rcases a' with ⟨o,c⟩|⟨r,d⟩ <;> rcases b' with ⟨o',c'⟩|⟨r',d'⟩
      · simp [c] at c'
      · exact False.elim (excl i o r')
      · exact False.elim (excl i o' r)
      · exact False.elim (d' d)
  have which (i s) (hs : f i=some s) : g i=some s ∨ h i=some s := by
    unfold f at hs
    split at hs
    · exact .inr hs
    · exact .inl hs
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro i hi
    cases e : col i with
    | false =>
      obtain ⟨s,hs⟩ := x.keep i (mem_select.mpr ⟨hi,e⟩)
      exact ⟨s,fromL i s hs⟩
    | true =>
      obtain ⟨s,hs⟩ := y.keep i (mem_select.mpr ⟨hi,e⟩)
      exact ⟨s,fromR i s hs⟩
  · intro i s hs
    rcases which i s hs with hh|hh
    · exact (x.active i s hh).elim (fun h' => .inl (mem_select.mp h').1)
        (fun h' => .inr (mem_select.mp h').1)
    · exact (y.active i s hh).elim (fun h' => .inl (mem_select.mp h').1)
        (fun h' => .inr (mem_select.mp h').1)
  · intro i s hs
    rcases which i s hs with hh|hh
    · exact ⟨vu s (x.slots i s hh).1,(x.slots i s hh).2⟩
    · exact ⟨zu s (y.slots i s hh).1,(y.slots i s hh).2⟩
  · intro i hi hd
    have dg : g i=none := by
      cases e : g i with
      | none => rfl
      | some s => have := fromL i s e; simp [hd] at this
    have dh : h i=none := by simpa [f,dg] using hd
    by_cases b : p i
    · apply Nat.le_trans (x.supp i (mem_select.mpr ⟨hi,b⟩) dg)
      apply Nat.mul_le_mul_left
      apply count_mono
      rintro j _ ⟨he,s,hs,hw⟩
      exact ⟨he,s,fromL _ _ hs,hw⟩
    · apply Nat.le_trans (y.supp i (mem_select.mpr ⟨hi,b⟩) dh)
      apply Nat.mul_le_mul_left
      apply count_mono
      rintro j _ ⟨he,s,hs,hw⟩
      exact ⟨he,s,fromR _ _ hs,hw⟩
  · intro s t ts ne all
    by_cases b : v.has s
    · apply x.leaf s t ts ne
      intro i hi
      exact (which i s (all i hi)).resolve_right (fun hh => apart s b (y.slots i s hh).1)
    · apply y.leaf s t ts ne
      intro i hi
      exact (which i s (all i hi)).resolve_left (fun hh => b (x.slots i s hh).1)


/-- Split the pending charge according to the two children and the
accepted list by the exact bisection theorem. Dyadic alignment prevents
any strict descendant from straddling the midpoint. -/
private theorem descend (h : Nat) (eq : u.size = 2^(h+1)) (al : u.size ∣ u.start)
    (st : Site a u old rem true)
    (ih : ∀ (v : Window), v.size = 2^h → v.size ∣ v.start →
      ∀ b r, Site a v b r false → Finish a v b r) : Finish a u old rem := by
  let m := 2^h
  have hm : 0 < m := Nat.pow_pos (by decide)
  have e : u.size = 2*m := by rw [eq,Nat.pow_succ,Nat.mul_comm]
  have d : m ∣ u.start := Nat.dvd_trans (by rw [e]; exact Nat.dvd_mul_left _ _) al
  let v : Window := ⟨u.start,m,hm⟩
  let z : Window := ⟨u.start+m,m,hm⟩
  have vu : v.inside u := by
    intro s hs
    simp only [v,Window.has] at hs ⊢
    omega
  have zu : z.inside u := by
    intro s hs
    simp only [z,Window.has] at hs ⊢
    omega
  have apart (s) (hv : v.has s) (hz : z.has s) : False := by
    simp only [v,z,Window.has] at hv hz
    omega
  let p := fun i => (a.I i).start < u.start+m
  let rl := select rem p
  let rr := select rem fun i => ¬p i
  have vl (i) (hi : i ∈ rl) : (a.I i).inside v := by
    obtain ⟨mem,left⟩ := mem_select.mp hi
    have h' := st.rl mem
    obtain ⟨k,hk⟩ := a.dyadic i h'
    have small := st.smaller rfl i mem
    rw [eq,hk] at small
    have klt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp small
    have div : (a.I i).size ∣ m := by
      rw [hk]
      exact Nat.pow_dvd_pow 2 (by omega)
    have high := gap (a.aligned i h') (Nat.dvd_trans div (Nat.dvd_add d (Nat.dvd_refl m))) left
    have low := (bounds (st.remin i mem)).1
    intro s hs
    simp only [v,Window.has] at hs ⊢
    omega
  have zr (i) (hi : i ∈ rr) : (a.I i).inside z := by
    obtain ⟨mem,right⟩ := mem_select.mp hi
    unfold p at right
    have high := (bounds (st.remin i mem)).2
    intro s hs
    simp only [z,Window.has] at hs ⊢
    omega
  let c := fun b : Bool => if b then pending P rr else pending P rl
  have inv := st.inv
  have costs : pending P rem = fun i => c false i + c true i :=
    funext (bill P rem p)
  rw [e,costs] at inv
  obtain ⟨col,split⟩ := Pricing.bisect_exact c st.onodup (by decide) hm inv
  have wide (i) (hi : i ∈ old) : m < (a.I i).size := by
    have := sz (st.oldin i hi)
    omega
  apply merge st p col vu zu apart
  · apply ih v rfl d
    refine ⟨fun _ hi => st.ol (mem_select.mp hi).1,fun _ hi => st.rl (mem_select.mp hi).1,
      select_sub.nodup st.onodup,select_sub.nodup st.rnodup,?_,vl,
      fun _ i hi => wide i (mem_select.mp hi).1,by simp,split false⟩
    intro i hi s hs
    exact st.oldin i (mem_select.mp hi).1 s (vu s hs)
  · apply ih z rfl (Nat.dvd_add d (Nat.dvd_refl _))
    refine ⟨fun _ hi => st.ol (mem_select.mp hi).1,fun _ hi => st.rl (mem_select.mp hi).1,
      select_sub.nodup st.onodup,select_sub.nodup st.rnodup,?_,zr,
      fun _ i hi => wide i (mem_select.mp hi).1,by simp,split true⟩
    intro i hi s hs
    exact st.oldin i (mem_select.mp hi).1 s (zu s hs)

private theorem traverse (a : Data P l w) (h : Nat) (u : Window)
    (eq : u.size = 2^h) (al : u.size ∣ u.start) (old rem : List α)
    (st : Site a u old rem false) : Finish a u old rem := by
  induction h generalizing u old rem with
  | zero =>
    apply enter st
    intro b r step
    exact stop step eq
  | succ h ih =>
    apply enter st
    intro b r step
    exact descend h eq al step ih

/-- An existential solution at an aligned root covering the raw palette.
No split, price, delay set or per-leaf degree estimate is assumed. -/
theorem solve (a : Data P l w) : ∃ u, Finish a u [] l := by
  let h := 2+w
  let root : Window := ⟨0,2^h,Nat.pow_pos (by decide)⟩
  refine ⟨root,traverse a h root rfl (Nat.dvd_zero _) [] l ?_⟩
  refine ⟨by simp,fun _ hi => hi,by simp,a.nd,by simp,?_,by simp,by simp,initial _ _ _ _ _⟩
  intro i hi s hs
  have x := (a.palette i hi).2
  have big : 2+w < 2^h := Nat.lt_two_pow_self
  simp only [Window.has,root] at hs ⊢
  omega

end ColoringRectangles.Traversal

