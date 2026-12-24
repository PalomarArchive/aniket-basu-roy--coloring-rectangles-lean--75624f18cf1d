module

public import RectRound.RateDegree
public import RectRound.Geometry
public import RectRound.PhaseBits
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Fractionally coloring one rate vector

Greedy reinsertion into a palette of fixed mass. At most one atom of the
palette is split at each reinsertion. This avoids expanding the rational
rates to an integer blow-up of the graph.
-/
open Finset Classical ColoringRectangles.Compression
namespace RectRound
namespace Rate
open PhaseBits

variable {n d : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

def Separated (A : Vertices n) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (R i).meets (R j)

def Free (i : Fin n) (A : Vertices n) : Prop := ∀ j ∈ A, ¬ (R i).meets (R j)

variable {R} {U V A : Vertices n} {i : Fin n}
  {S : Fin d → Vertices n} {a : Fin d → ℚ} {w : Fin n → ℚ}

theorem free_insert (h : Separated R A) (f : Free R i A) :
    Separated R (insert i A) := by
  intro u hu0 v hv0 ne
  rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
  · exact (ne rfl).elim
  · exact f v hv
  · rintro ⟨x,y,hu',hv'⟩
    exact f u hu ⟨x,y,hv',hu'⟩
  · exact h u hu v hv ne

structure Cut (a : Fin d → ℚ) (F : Finset (Fin d)) (q : ℚ) where
  C : Finset (Fin d)
  sub : C ⊆ F
  t : Fin d
  tf : t ∈ F
  tn : t ∉ C
  e : ℚ
  en : 0 ≤ e
  et : e ≤ a t
  eq : e + (∑ k ∈ C, a k) = q

/-- Scan free atoms by index and stop at the first prefix whose total
reaches q. Only the last atom of that prefix may need to be split. -/
def split_atoms (a : Fin d → ℚ) (F : Finset (Fin d)) {q : ℚ}
    (pos : 0 < q) (enough : q ≤ ∑ k ∈ F, a k) :
    Cut a F q := by
  let P := F.filter fun t => q ≤ ∑ k ∈ F.filter (· ≤ t), a k
  have ne : F.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at enough
    exact (not_le.mpr pos) enough
  have pn : P.Nonempty := by
    obtain ⟨u,hu,last⟩ := F.exists_max_image id ne
    have eq : F.filter (· ≤ u) = F := filter_true_of_mem (fun j hj => last j hj)
    exact ⟨u,mem_filter.mpr ⟨hu,by rw [eq]; exact enough⟩⟩
  let t := P.min' pn
  have ht : t ∈ P := P.min'_mem pn
  obtain ⟨tf,bound⟩ := mem_filter.mp ht
  let C := F.filter (· < t)
  have sub : C ⊆ F := filter_subset _ _
  have tn : t ∉ C := fun h => lt_irrefl _ (mem_filter.mp h).2
  have low : (∑ k ∈ C, a k) < q := by
    rcases C.eq_empty_or_nonempty with emp|nc
    · rw [emp,sum_empty]; exact pos
    obtain ⟨s,hs,last⟩ := C.exists_max_image id nc
    obtain ⟨sf,st⟩ := mem_filter.mp hs
    have eq : F.filter (· ≤ s) = C := by
      ext j
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_le_of_lt (mem_filter.mp h).2 st⟩
      · intro h
        exact mem_filter.mpr ⟨sub h,last j h⟩
    apply lt_of_not_ge
    intro h
    have sp : s ∈ P := mem_filter.mpr ⟨sf,by rw [eq]; exact h⟩
    exact (not_le.mpr st) (P.min'_le s sp)
  have eq : F.filter (· ≤ t) = insert t C := by
    ext j
    constructor
    · intro h
      obtain ⟨jf,jt⟩ := mem_filter.mp h
      rcases jt.eq_or_lt with e|e
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨jf,e⟩))
    · intro h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨tf,le_rfl⟩
      · exact mem_filter.mpr ⟨sub h,(mem_filter.mp h).2.le⟩
  rw [eq,sum_insert tn] at bound
  exact ⟨C,sub,t,tf,tn,q - ∑ k ∈ C, a k,sub_nonneg.mpr low.le,
    sub_le_iff_le_add.mpr bound,sub_add_cancel _ _⟩

/-- The hypothesis keeps the classical decision procedure used by the
geometric lemmas. The executable search below uses endpoint comparisons. -/
def HasLight (R : Fin n → Rect α) (w : Fin n → ℚ) (U : Vertices n) (c : ℚ) : Prop :=
  ∀ A ⊆ U, A.Nonempty →
    ∃ i ∈ A, (∑ j ∈ A, if (R i).meets (R j) then w j else 0) ≤ c

section Computation

theorem meets_iff (A B : Rect α) :
    (A.left ≤ B.right ∧ B.left ≤ A.right ∧ A.bottom ≤ B.top ∧ B.bottom ≤ A.top) ↔
    A.meets B := by
  constructor
  · rintro ⟨lr,rl,bt,tb⟩
    exact ⟨max A.left B.left, max A.bottom B.bottom,
      ⟨⟨le_max_left _ _,max_le A.widthOK rl⟩,le_max_left _ _,max_le A.heightOK tb⟩,
      ⟨le_max_right _ _,max_le lr B.widthOK⟩,le_max_right _ _,max_le bt B.heightOK⟩
  · rintro ⟨x,y,a,b⟩
    exact ⟨a.1.1.trans b.1.2,b.1.1.trans a.1.2,a.2.1.trans b.2.2,b.2.1.trans a.2.2⟩

local instance meetsDecidable (A B : Rect α) : Decidable (A.meets B) :=
  decidable_of_iff _ (meets_iff A B)

local instance freeDecidable (R : Fin n → Rect α) (i : Fin n) (A : Vertices n) :
    Decidable (Free R i A) := by
  unfold Free
  infer_instance

/-- Every occupied atom is paid for by at least one neighbor. -/
private theorem blocked_mass (R : Fin n → Rect α) (i : Fin n)
    (sub : ∀ k, S k ⊆ A) (nn : ∀ k, 0 ≤ a k)
    (cov : ∀ j ∈ A, (∑ k, if j ∈ S k then a k else 0) = w j) :
    (∑ k ∈ univ.filter (fun k => ¬ Free R i (S k)), a k) ≤
      ∑ j ∈ A, if (R i).meets (R j) then w j else 0 := by
  let b (k : Fin d) (j : Fin n) :=
    if (R i).meets (R j) then (if j ∈ S k then a k else 0) else 0
  have pos (k : Fin d) (j : Fin n) (_ : j ∈ A) : 0 ≤ b k j := by
    unfold b
    split
    · split; exact nn k; exact le_rfl
    · exact le_rfl
  rw [sum_filter]
  calc
    _ ≤ ∑ k, ∑ j ∈ A, b k j := by
      refine sum_le_sum fun k _ => ?_
      split
      next h =>
        unfold Free at h
        push_neg at h
        obtain ⟨j, hj, e⟩ := h
        have step := single_le_sum (pos k) (sub k hj)
        simpa only [b,if_pos e,if_pos hj] using step
      next => exact sum_nonneg (pos k)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      by_cases h : (R i).meets (R j) <;> simp [b, h, cov j hj]

theorem free_mass {c : ℚ} (hi : i ∈ V)
    (small : (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ c)
    (sub : ∀ k, S k ⊆ V.erase i) (nn : ∀ k, 0 ≤ a k) (total : ∑ k, a k = c)
    (cov : ∀ j ∈ V.erase i, (∑ k, if j ∈ S k then a k else 0) = w j) :
    w i ≤ ∑ k ∈ univ.filter (fun k => Free R i (S k)), a k := by
  have b := blocked_mass R i sub nn cov
  have a0 : (R i).atPoint (R i).left (R i).bottom :=
    ⟨⟨le_rfl,(R i).widthOK⟩,le_rfl,(R i).heightOK⟩
  have self : (R i).meets (R i) := ⟨_,_,a0,a0⟩
  rw [← sum_erase_add _ _ hi, if_pos self] at small
  have split := sum_filter_add_sum_filter_not univ (fun k => Free R i (S k)) a
  linarith only [b,small,total,split]

def addSets (S : Fin d → Vertices n) (C : Finset (Fin d))
    (t : Fin d) (i : Fin n) : Fin (d+1) → Vertices n :=
  Fin.cons (α := fun _ => Vertices n) (insert i (S t))
    (fun k => if k ∈ C then insert i (S k) else S k)

def addWeights (a : Fin d → ℚ) (t : Fin d) (e : ℚ) : Fin (d+1) → ℚ :=
  Fin.cons (α := fun _ => ℚ) e (fun k => a k - if k = t then e else 0)

theorem new_coverage (sub : ∀ k, S k ⊆ V.erase i)
    {C : Finset (Fin d)} {t : Fin d} (tn : t ∉ C) (a : Fin d → ℚ) (e : ℚ) :
    (∑ k, if i ∈ addSets S C t i k then addWeights a t e k else 0) =
    e + ∑ k ∈ C, a k := by
  rw [Fin.sum_univ_succ]
  simp only [addSets,addWeights,Fin.cons_zero,Fin.cons_succ,mem_insert_self,if_true]
  congr 1
  conv_rhs => rw [← univ_inter C, ← sum_ite_mem]
  refine sum_congr rfl fun k _ => ?_
  by_cases hc : k ∈ C
  · have ne : k ≠ t := fun eq => tn (eq ▸ hc)
    simp [hc,ne]
  · have ni : i ∉ S k := fun h => (mem_erase.mp (sub k h)).1 rfl
    simp [hc,ni]

theorem old_coverage (S : Fin d → Vertices n) (C : Finset (Fin d))
    (t : Fin d) (a : Fin d → ℚ) (e : ℚ) {j : Fin n} (ne : j ≠ i) :
    (∑ k, if j ∈ addSets S C t i k then addWeights a t e k else 0) =
    ∑ k, if j ∈ S k then a k else 0 := by
  rw [Fin.sum_univ_succ]
  simp only [addSets,addWeights,Fin.cons_zero,Fin.cons_succ,mem_insert,ne,false_or]
  let part := if j ∈ S t then e else 0
  have eq (k : Fin d) :
      (if j ∈ (if k ∈ C then insert i (S k) else S k)
       then a k - (if k = t then e else 0) else 0) =
      (if j ∈ S k then a k else 0) - (if k = t then part else 0) := by
    by_cases kt : k = t
    · subst k
      by_cases hc : t ∈ C <;> by_cases hj : j ∈ S t <;> simp [hc,hj,part,ne]
    · by_cases hc : k ∈ C <;> simp [hc,kt,ne]
  simp only [eq,sum_sub_distrib]
  simp [part]

/-- The intermediate result on the remaining support. Every returned
weight belongs to every common grid of the rates and the initial cost. -/
structure PartialPalette (R : Fin n → Rect α) (w : Fin n → ℚ) (V : Vertices n) (c : ℚ) where
  d : ℕ
  S : Fin d → Vertices n
  a : Fin d → ℚ
  num : d ≤ V.card + 1
  ss : ∀ k, S k ⊆ V
  sep : ∀ k, Separated R (S k)
  an : ∀ k, 0 ≤ a k
  grid : ∀ D, Grid D c → (∀ i, Grid D (w i)) → ∀ k, Grid D (a k)
  tot : (∑ k, a k) = c
  cov : ∀ j ∈ V, (∑ k, if j ∈ S k then a k else 0) = w j

/-- Find the least eligible vertex by scanning all closed neighborhoods. -/
def pickLight {c : ℚ} (light : HasLight R w U c) (sub : V ⊆ U)
    (ne : V.Nonempty) :
    {i // i ∈ V ∧ (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ c} := by
  let P := V.filter fun i => (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ c
  have pn : P.Nonempty := by
    obtain ⟨i,hi,h⟩ := light V sub ne
    refine ⟨i,mem_filter.mpr ⟨hi,le_trans (le_of_eq ?_) h⟩⟩
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hit : (R i).meets (R j) <;> simp [hit]
  exact ⟨P.min' pn,mem_filter.mp (P.min'_mem pn)⟩

/-- Delete a light vertex, recurse, then split a single free atom when
reinserting it. All data are computed from the endpoints and the rates. -/
def computePalette {c : ℚ} (cn : 0 ≤ c) (light : HasLight R w U c)
    (pos : ∀ j ∈ U, 0 < w j) {V : Vertices n} (sub : V ⊆ U) :
    PartialPalette R w V c := by
  by_cases emp : V = ∅
  · refine ⟨1,fun _ => ∅,fun _ => c,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [emp,Separated,cn]
    exact fun _ h _ => h
  · obtain ⟨i,hi,small⟩ := pickLight light sub (nonempty_iff_ne_empty.mpr emp)
    obtain ⟨d,S,a,num,ss,sep,an,grid,tot,cov⟩ :=
      computePalette cn light pos ((erase_subset i V).trans sub)
    let F := univ.filter (fun k => Free R i (S k))
    have avail : w i ≤ ∑ k ∈ F, a k := free_mass hi small ss an tot cov
    obtain ⟨C,hC,t,ht,tn,e,en,et,eq⟩ := split_atoms a F (pos i (sub hi)) avail
    have old (k : Fin d) : S k ⊆ V := (ss k).trans (erase_subset i V)
    refine ⟨d+1,addSets S C t i,addWeights a t e,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [card_erase_add_one hi] at num
      exact Nat.add_le_add_right num 1
    · intro k
      cases k using Fin.cases with
      | zero =>
        simpa only [addSets,Fin.cons_zero] using insert_subset hi (old t)
      | succ k =>
        simp only [addSets, Fin.cons_succ]
        split
        · exact insert_subset hi (old k)
        · exact old k
    · intro k
      cases k using Fin.cases with
      | zero =>
        simpa only [addSets,Fin.cons_zero] using
          free_insert (sep t) (mem_filter.mp ht).2
      | succ k =>
        simp only [addSets,Fin.cons_succ]
        split
        next hk => exact free_insert (sep k) (mem_filter.mp (hC hk)).2
        next => exact sep k
    · intro k
      cases k using Fin.cases with
      | zero => simpa only [addWeights,Fin.cons_zero] using en
      | succ k =>
        simp only [addWeights,Fin.cons_succ]
        by_cases h : k = t
        · simpa [h] using sub_nonneg.mpr et
        · simpa [h] using an k
    · intro D gc gw k
      have ga := grid D gc gw
      obtain ⟨ge,gr⟩ := split_grid a C t ga (gw i) en et eq
      cases k using Fin.cases with
      | zero => simpa only [addWeights,Fin.cons_zero] using ge
      | succ k =>
        by_cases h : k = t
        · simpa [addWeights,h] using gr
        · simpa [addWeights,h] using ga k
    · rw [Fin.sum_univ_succ]
      simp [addWeights,sum_sub_distrib,tot]
    · intro j hj
      by_cases h : j = i
      · subst j
        exact (new_coverage ss tn a e).trans eq
      · exact (old_coverage S C t a e h).trans (cov j (mem_erase.mpr ⟨h,hj⟩))
termination_by V.card
decreasing_by exact card_lt_card (erase_ssubset hi)

end Computation

/-- The atoms include unused palette mass. Keeping that mass as an empty
class keeps the total mass fixed even for the empty instance. -/
theorem palette_grid {c : ℚ} (cn : 0 ≤ c)
    (light : ∀ A ⊆ U, A.Nonempty →
      ∃ i ∈ A, (∑ j ∈ A, if (R i).meets (R j) then w j else 0) ≤ c)
    (pos : ∀ j ∈ U, 0 < w j) (sub : V ⊆ U) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ V.card + 1 ∧ (∀ k, S k ⊆ V) ∧ (∀ k, Separated R (S k)) ∧
      (∀ k, 0 ≤ a k) ∧ (∀ D, Grid D c → (∀ i, Grid D (w i)) → ∀ k, Grid D (a k)) ∧
      (∑ k, a k) = c ∧
      ∀ j ∈ V, (∑ k, if j ∈ S k then a k else 0) = w j := by
  obtain ⟨d,S,a,num,ss,sep,an,grid,tot,cov⟩ := computePalette cn light pos sub
  exact ⟨d,S,a,num,ss,sep,an,grid,tot,cov⟩

theorem palette {c : ℚ} (cn : 0 ≤ c)
    (light : ∀ A ⊆ U, A.Nonempty →
      ∃ i ∈ A, (∑ j ∈ A, if (R i).meets (R j) then w j else 0) ≤ c)
    (pos : ∀ j ∈ U, 0 < w j) (sub : V ⊆ U) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ V.card + 1 ∧ (∀ k, S k ⊆ V) ∧ (∀ k, Separated R (S k)) ∧
      (∀ k, 0 ≤ a k) ∧ (∑ k, a k) = c ∧
      ∀ j ∈ V, (∑ k, if j ∈ S k then a k else 0) = w j := by
  obtain ⟨d,S,a,num,ss,sep,an,_,tot,cov⟩ := palette_grid cn light pos sub
  exact ⟨d,S,a,num,ss,sep,an,tot,cov⟩

theorem PartialPalette.ind {c : ℚ} (P : PartialPalette R w V c) (k : Fin P.d) :
    Indep (points R) (P.S k) := by
  intro p
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ui,pi⟩ := mem_inter.mp hi
  obtain ⟨uj,pj⟩ := mem_inter.mp hj
  by_contra ne
  exact P.sep k i ui j uj ne ((points_meet R i j).mpr ⟨p,pi,pj⟩)

theorem PartialPalette.svc {c : ℚ} (P : PartialPalette R w V c)
    (nn : ∀ i, 0 ≤ w i) (supp : ∀ i, 0 < w i → i ∈ V) (i : Fin n) :
    (∑ k, if i ∈ P.S k then P.a k else 0) = w i := by
  by_cases hi : i ∈ V
  · exact P.cov i hi
  have zero : w i = 0 := le_antisymm
    (le_of_not_gt fun hp => hi (supp i hp)) (nn i)
  rw [zero]
  exact sum_eq_zero fun k _ => if_neg fun h => hi (P.ss k h)

/-- Convert the separated classes on the positive support to a point-table
coloring of the ambient family. Zero rates receive exactly zero mass. -/
theorem paletteColor_grid {c : ℚ} {B : Vertices n} (cn : 0 ≤ c)
    (nn : ∀ i, 0 ≤ w i) (sub : B ⊆ U) (pos : ∀ i ∈ B, 0 < w i)
    (supp : ∀ i, 0 < w i → i ∈ B)
    (light : ∀ A ⊆ B, A.Nonempty →
      ∃ i ∈ A, (∑ j ∈ A, if (R i).meets (R j) then w j else 0) ≤ c) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ U.card + 1 ∧ (∀ k, S k ⊆ U) ∧ (∀ k, Indep (points R) (S k)) ∧
      (∀ k, 0 ≤ a k) ∧ (∀ D, Grid D c → (∀ i, Grid D (w i)) → ∀ k, Grid D (a k)) ∧
      (∑ k, a k) = c ∧
      (∀ i, (∑ k, if i ∈ S k then a k else 0) = w i) := by
  let P := computePalette cn light pos (Finset.Subset.refl B)
  exact ⟨P.d,P.S,P.a,P.num.trans (Nat.add_le_add_right (card_le_card sub) 1),
    fun k => (P.ss k).trans sub,P.ind,P.an,P.grid,P.tot,P.svc nn supp⟩

theorem paletteColor {c : ℚ} {B : Vertices n} (cn : 0 ≤ c)
    (nn : ∀ i, 0 ≤ w i) (sub : B ⊆ U) (pos : ∀ i ∈ B, 0 < w i)
    (supp : ∀ i, 0 < w i → i ∈ B)
    (light : ∀ A ⊆ B, A.Nonempty →
      ∃ i ∈ A, (∑ j ∈ A, if (R i).meets (R j) then w j else 0) ≤ c) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ U.card + 1 ∧ (∀ k, S k ⊆ U) ∧ (∀ k, Indep (points R) (S k)) ∧
      (∀ k, 0 ≤ a k) ∧ (∑ k, a k) = c ∧
      (∀ i, (∑ k, if i ∈ S k then a k else 0) = w i) := by
  obtain ⟨d,S,a,num,ss,sep,an,_,tot,cov⟩ := paletteColor_grid cn nn sub pos supp light
  exact ⟨d,S,a,num,ss,sep,an,tot,cov⟩

end Rate

variable {n : ℕ} {α : Type} [LinearOrder α]

/-- Fractional coloring of a tight rate vector. A private mark is unnecessary.
Only positive rates need a horizontal slice of total rate at most one. The
output is exact on every vertex, including those outside the support. -/
theorem rateColor (R : Fin n → Rect α) (U : Vertices n) (w : Fin n → ℚ)
    (nn : ∀ i, 0 ≤ w i) (supp : ∀ i, 0 < w i → i ∈ U)
    (tight : ∀ i ∈ U, 0 < w i → ∃ y, (R i).bottom ≤ y ∧ y ≤ (R i).top ∧
      (∑ j ∈ U, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ≤ 1) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ U.card + 1 ∧ (∀ k, S k ⊆ U) ∧ (∀ k, Indep (points R) (S k)) ∧
      (∀ k, 0 ≤ a k) ∧ (∑ k, a k) = 6 ∧
      (∀ i, (∑ k, if i ∈ S k then a k else 0) = w i) := by
  let B := U.filter fun i => 0 < w i
  have sub : B ⊆ U := filter_subset _ _
  have pos (i : Fin n) (hi : i ∈ B) := (mem_filter.mp hi).2
  have ex (i : Fin n) : ∃ y, i ∈ B →
      (R i).bottom ≤ y ∧ y ≤ (R i).top ∧
      (∑ j ∈ U, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ≤ 1 := by
    by_cases hi : i ∈ B
    · obtain ⟨y,h⟩ := tight i (sub hi) (pos i hi)
      exact ⟨y,fun _ => h⟩
    · exact ⟨(R i).bottom,fun h => (hi h).elim⟩
  obtain ⟨m,mark⟩ := Classical.axiomOfChoice ex
  have good : Rate.Good R m w B := by
    intro i hi
    obtain ⟨bot,top,bound⟩ := mark i hi
    refine ⟨⟨bot,top⟩,?_⟩
    unfold Rate.Hit
    exact (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => by split; exact nn j; exact le_rfl)).trans bound
  refine Rate.paletteColor (by norm_num) nn sub pos
    (fun i hp => mem_filter.mpr ⟨supp i hp,hp⟩) ?_
  exact fun _ h ne => Rate.light good nn h ne (fun j hj => pos j (h hj))

end RectRound
