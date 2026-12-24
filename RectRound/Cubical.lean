module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
A finite cubical intermediate value theorem. All cochains are evaluated
modulo two. A face is given by a lower corner and a set of unit directions.
The induction constructs a cocycle supported on faces seeing both values
of each prescribed bit. The sum over all top cells is one by telescoping.
-/
noncomputable section
namespace RectRound.Grid
open Finset
variable {ι : Type} [DecidableEq ι]

abbrev Pt (ι : Type) := ι → ℕ
abbrev Form (ι : Type) := Finset ι → Pt ι → ZMod 2

def push (x : Pt ι) (i : ι) (k : ℕ) : Pt ι :=
  fun j => if j = i then x j + k else x j

theorem twice (x : ZMod 2) : x+x=0 := by
  have h := congrArg (fun t : ZMod 2 => t*x) (show (1:ZMod 2)+1=0 by decide)
  simpa [add_mul] using h

theorem pushes (x : Pt ι) (i j : ι) :
    push (push x i 1) j 1 = push (push x j 1) i 1 := by
  ext k
  by_cases h : k = i <;> by_cases e : k = j <;> simp only [push,if_pos,if_neg, h, e] <;> split <;> rfl

def d (f : Form ι) : Form ι :=
  fun s x => ∑ i ∈ s, (f (s.erase i) x + f (s.erase i) (push x i 1))

theorem square (f : Form ι) (s : Finset ι) (x : Pt ι) : d (d f) s x = 0 := by
  let term := fun i j =>
    let u := (s.erase i).erase j
    (f u x + f u (push x j 1)) + (f u (push x i 1) + f u (push (push x i 1) j 1))
  have symm (i j : ι) : term i j = term j i := by
    have ee : (s.erase i).erase j = (s.erase j).erase i := by
      ext w; simp [and_left_comm]
    dsimp [term]
    rw [ee,pushes x i j]
    ac_rfl
  have fact : d (d f) s x =
      ∑ p ∈ s ×ˢ s, if p.2 = p.1 then 0 else term p.1 p.2 := by
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    simp only [d, ← sum_add_distrib]
    have e : s.erase i = s.filter (fun j => j ≠ i) := by ext; simp [and_comm]
    change ∑ j ∈ s.erase i, term i j = _
    rw [e, sum_filter]
    simp only [ne_eq, ite_not]
  rw [fact]
  apply sum_involution (fun p _ => Prod.swap p)
  · rintro ⟨i,j⟩ _
    simp only [Prod.swap, symm j i, eq_comm (a := i), twice]
  · rintro ⟨i,j⟩ _ hn he
    simp only [Prod.swap, Prod.mk.injEq] at he
    simp [he.1] at hn
  · rintro ⟨i,j⟩ h
    simpa [mem_product,and_comm] using h
  · intros; rfl

def Face (s : Finset ι) (x y : Pt ι) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0

theorem facet {s : Finset ι} {i : ι} (hi : i ∈ s) (x : Pt ι)
    {k : ℕ} (hk : k ≤ 1) {y : Pt ι} (hy : Face (s.erase i) (push x i k) y) :
    Face s x y := by
  intro j
  specialize hy j
  by_cases e : j = i
  · subst j; simp [push,hi] at hy ⊢; omega
  · simpa [push,e] using hy

@[simp] theorem push_zero (x : Pt ι) (i : ι) : push x i 0 = x := by
  ext; simp [push]

variable [Fintype ι]
def box (N : ℕ) (s : Finset ι) : Finset (Pt ι) :=
  Fintype.piFinset fun i => if i ∈ s then range N else {0}

theorem in_box {N : ℕ} {s : Finset ι} {x : Pt ι} :
    x ∈ box N s ↔ ∀ i, if i ∈ s then x i < N else x i = 0 := by
  rw [box,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  split <;> simp

theorem sum_axis (N : ℕ) {s : Finset ι} {i : ι} (hi : i ∈ s) (f : Pt ι → ZMod 2) :
    (∑ x ∈ box N s, f x) =
      ∑ x ∈ box N (s.erase i), ∑ k ∈ range N, f (push x i k) := by
  symm
  rw [← sum_product']
  apply sum_bij' (fun p _ => push p.1 i p.2) (fun x _ => (Function.update x i 0, x i))
  · rintro ⟨x,k⟩ hp
    obtain ⟨hx,hk⟩ := mem_product.mp hp
    rw [in_box] at hx ⊢
    intro j
    by_cases h : j = i
    · subst j;simpa [push,hi,show x i = 0 by simpa using hx i] using mem_range.mp hk
    · simpa [push,h] using hx j
  · intro x hx
    rw [mem_product,in_box,mem_range]
    rw [in_box] at hx
    refine ⟨?_, by simpa [hi] using hx i⟩
    intro j
    by_cases h : j = i
    · subst j;simp
    · simpa [h] using hx j
  · rintro ⟨x,k⟩ hp
    have h : x i = 0 := by simpa using (in_box.mp (mem_product.mp hp).1 i)
    refine Prod.ext ?_ (by simp [push,h])
    funext j
    by_cases e : j = i
    · subst j; simp [h]
    · simp [push,e]
  · intro x _
    funext j
    by_cases e : j = i
    · subst j; simp [push]
    · simp [push,e]
  · intros; rfl

theorem telescope (N : ℕ) (s : Finset ι) (f : Form ι) :
    (∑ x ∈ box N s, d f s x) = ∑ i ∈ s, ∑ x ∈ box N (s.erase i),
      (f (s.erase i) x + f (s.erase i) (push x i N)) := by
  unfold d
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_axis N hi]
  apply sum_congr rfl
  intro x hx
  have step (k : ℕ) : push (push x i k) i 1 = push x i (k+1) := by
    funext j
    by_cases h : j=i <;> simp [push,h,Nat.add_assoc]
  simp only [step]
  clear hx
  induction N with
  | zero => simp [twice]
  | succ n ih =>
    rw [sum_range_succ,ih,add_assoc,← add_assoc (f _ (push x i n)), twice, zero_add]

def sees (g : ι → Pt ι → ZMod 2) (s : Finset ι) (x : Pt ι) (i : ι) : Prop :=
  ∃ y z, Face s x y ∧ Face s x z ∧ g i y ≠ g i z

theorem signed_sum (N : ℕ) (g : ι → Pt ι → ZMod 2)
    (lo : ∀ i x, x i = 0 → g i x = 1) (hi : ∀ i x, x i = N → g i x = 0)
    (s : Finset ι) : ∃ F : Form ι, (∀ t x, d F t x = 0) ∧
      (∀ t x, F t x ≠ 0 → ∀ i ∈ s, sees g t x i) ∧
      (∑ x ∈ box N s, F s x) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 1, by simp [d,twice], by simp, ?_⟩
    have e : box (ι := ι) N ∅ = {fun _ => 0} := by
      ext x
      simp [in_box, funext_iff]
    simp [e]
  | @insert k s hk ih =>
    obtain ⟨F,closed,supp,tot⟩ := ih
    let G : Form ι := fun t x => g k x * F t x
    refine ⟨d G, square G, ?_, ?_⟩
    · intro t x hn i hi'
      rcases mem_insert.mp hi' with rfl | his
      · by_contra h
        apply hn
        have eq (j : ι) (hj : j ∈ t) : g i (push x j 1) = g i x := by
          by_contra ne
          refine h ⟨push x j 1,x,?_,by intro l; simp,ne⟩
          intro l
          by_cases hl : l=j
          · subst l; simp [push,hj]
          · simp [push,hl]
        have : d G t x = g i x * d F t x := by
          rw [d,d,mul_sum]
          apply sum_congr rfl
          intro j hj
          simp only [G,eq j hj,mul_add]
        rw [this,closed,mul_zero]
      · obtain ⟨j,hj,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
        have lift (a : ℕ) (ha : a ≤ 1) (h : G (t.erase j) (push x j a) ≠ 0) :
            sees g t x i := by
          have hF : F (t.erase j) (push x j a) ≠ 0 := by
            intro he
            exact h (by simp [G,he])
          obtain ⟨y,z,hy,hz,ne⟩ := supp _ _ hF i his
          exact ⟨y,z,facet hj x ha hy,facet hj x ha hz,ne⟩
        by_cases a : G (t.erase j) x = 0
        · apply lift 1 le_rfl
          simpa only [a,zero_add] using hne
        · exact lift 0 (by decide) (by simpa)
    · rw [telescope,sum_eq_single k]
      · rw [erase_insert hk]
        convert tot using 1
        apply sum_congr rfl
        intro x hx
        have h : x k = 0 := by simpa [hk] using (in_box.mp hx k)
        simp [G,lo k x h,hi k (push x k N) (by simp [push,h])]
      · intro i hi' ne
        have his := (mem_insert.mp hi').resolve_left ne
        apply sum_eq_zero
        intro x hx
        have h : x i = 0 := by simpa using in_box.mp hx i
        let t := (insert k s).erase i
        have zero (v : Pt ι) (b : ∃ a, v i = a ∧ (∀ w, w i = a → g i w = g i v)) :
            G t v = 0 := by
          suffices F t v = 0 by simp [G,this]
          by_contra hn
          obtain ⟨y,z,hy,hz,hn⟩ := supp _ _ hn i his
          obtain ⟨a,e,H⟩ := b
          have same {w : Pt ι} (hw : Face t v w) : w i = a := by
            specialize hw i
            simp [t,e] at hw
            omega
          exact hn ((H _ (same hy)).trans (H _ (same hz)).symm)
        have hN : push x i N i = N := by simp [push,h]
        exact (congrArg₂ (· + ·) (zero x ⟨0,h,fun w hw => (lo i w hw).trans (lo i x h).symm⟩)
          (zero _ ⟨N,hN,fun w hw => (hi i w hw).trans (hi i _ hN).symm⟩)).trans (zero_add _)
      · simp

theorem cube (N : ℕ) (g : ι → Pt ι → ZMod 2)
    (lo : ∀ i x, x i = 0 → g i x = 1) (hi : ∀ i x, x i = N → g i x = 0) :
    ∃ x ∈ box N (univ : Finset ι), ∀ i, sees g univ x i := by
  obtain ⟨F,_,supp,tot⟩ := signed_sum N g lo hi univ
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero (tot ▸ (by decide : (1:ZMod 2) ≠ 0) :
    (∑ x ∈ box N univ, F univ x) ≠ 0)
  exact ⟨x,hx,fun i => supp _ _ hn i (mem_univ i)⟩

end RectRound.Grid
