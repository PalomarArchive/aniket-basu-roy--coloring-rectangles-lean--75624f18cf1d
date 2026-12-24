module

public import ColoringRectangles.Alignment
public import ColoringRectangles.Schedule
public import ColoringRectangles.Ordinary

@[expose] public section

/-!
# Total charge (Lemma 12) and its use in the admission step

The row bound takes an actual witness family, a compatible placement and the
promotion test outcomes. We charge in half-units. We first bound all the
allowances, including incidences that need never be used. The deterministic
split then spends exactly two half-units per nonexempt overlapping edge.
-/
namespace ColoringRectangles.Lemma12
open Layer Geometry WitnessBridge Totals Charge Row
noncomputable section
open Classical
variable {α : Type} {F : Family α} {P : α → Placed} {t i : α} {u : Nat}

theorem quotient (a : Alignment F P) (ht : t ∈ F.L) (u : Nat) :
    (P t).cell / (u : Int) = cell F t (u*(P t).size) := by
  rw [a.cell t ht]
  unfold cell
  rw [← Int.natCast_ediv,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem baseSources (a : Alignment F P) (ht : t ∈ F.L)
    (hu : u ∈ ratios) (hj : jpos (P t) u ≤ 3) :
    count F.L (fun i => atRatio (P t) (P i) u true true)
      ≤ 2*u*(jpos (P t) u + 1)*(P t).size := by
  have hpos : 0 < u := by simp [ratios] at hu; omega
  have hp := a.positive ht
  have casesz : 1 < u*(P t).size ∨ u*(P t).size = 1 ∧ jpos (P t) u = 0 := by
    by_cases h : 1 < u*(P t).size
    · exact Or.inl h
    have eq := Nat.mul_pos hpos hp
    have one : u = 1 := by have := Nat.le_mul_of_pos_right u hp; omega
    refine Or.inr ⟨by omega, ?_⟩
    subst u
    cases hs : (P t).sign <;> simp [jpos, Placed.slot, hs] at hj ⊢ <;> omega
  have bound := baseHitsBound F ht casesz hj (fun _ => True) id
    (fun i => atRatio (P t) (P i) u true true) (by
      intro i hi _ hit
      change atRatio (P t) (P i) u true true at hit
      obtain ⟨sz,_,ba,idx,cr,ret⟩ := hit
      rw [a.rect i hi,a.rect t ht] at cr
      rw [a.rect t ht, a.mark i hi] at ret
      refine ⟨cr, ((a.base i hi).mp ba).trans sz,fun y => ret ⟨rfl,ba,y⟩,?_⟩
      rw [a.cell i hi,sz,quotient a ht u] at idx
      simp only [dir,offset,if_true,Int.one_mul] at idx
      omega)
  have all : select F.L (fun _ => True) = F.L := by simp [select]
  rw [all,List.map_id] at bound
  rw [show 2*u*(jpos (P t) u+1)*(P t).size =
      2*(jpos (P t) u+1)*(u*(P t).size) by ac_rfl]
  exact bound

def partners (F : Family α) (P : α → Placed) (t : α) :=
  select F.L (fun i => Overlap (P i) (P t))

theorem sub : (partners F P t).Sublist F.L := List.filter_sublist

theorem overlap (hi : i ∈ partners F P t) : Overlap (P i) (P t) := (member.mp hi).2

theorem ratioPower (a : Alignment F P) (ht : t ∈ F.L) (hu : u ∈ ratios) :
    ∃ h : Nat, u*(P t).size = 2^h := by
  obtain ⟨k,hk⟩ := a.dyadic ht
  rw [hk]
  simp [ratios] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact ⟨k, Nat.one_mul _⟩
  · exact ⟨1+k, by rw [Nat.pow_add]⟩
  · exact ⟨2+k, by rw [Nat.pow_add]⟩
  · exact ⟨3+k, by rw [Nat.pow_add]⟩

theorem asInter (a : Alignment F P) (t : α) (u : Nat) (d : Bool) :
    promoteds (partners F P t) P (P t) u d =
      inter F (fun i => Overlap (P i) (P t) ∧ atRatio (P t) (P i) u d false) := by
  unfold promoteds partners inter
  have filt : ∀ (p q : α → Prop), select (select F.L p) q =
      select F.L (fun i => p i ∧ q i) := by
    intro p q
    simp [select,List.filter_filter, Function.comp_def, Bool.and_comm]
  rw [filt]
  exact List.map_congr_left fun i hi => a.rect i (member.mp hi).1

theorem tree (a : Alignment F P) (ht : t ∈ F.L) (s : Schedule F P t)
    (hu : u ∈ ratios) (d : Bool) (hj : d = true → jpos (P t) u ≤ 3) :
    TreeAt (partners F P t) P (P t) u d := by
  have hu0 : 0 < u := by simp [ratios] at hu; omega
  have hp := a.positive ht
  obtain ⟨h,eq⟩ := ratioPower a ht hu
  have le : (P t).size ≤ 2^h := eq ▸ Nat.le_mul_of_pos_left _ hu0
  have bit : decide (u > 1) = decide ((P t).size < 2^h) := by
    rw [← eq]
    by_cases big : u > 1
    · have z := Nat.mul_lt_mul_of_pos_right big hp
      rw [Nat.one_mul] at z
      simp [big,z]
    · have z : u = 1 := by omega
      simp [z]
  have idx : offset (P t) u d ≤ 4 := by
    cases d <;> simp [offset] at hj ⊢ <;> omega
  obtain ⟨Q,S,tests⟩ := s.tests d h le
  unfold TreeAt
  rw [a.rect t ht,asInter a, quotient a ht u,eq,bit]
  apply treeFromTests tests ht idx
  intro i hi pick
  obtain ⟨sz,sg,ba,ix,cr,_⟩ := pick.2
  rw [a.rect i hi, a.rect t ht] at cr
  rw [a.cell i hi,sz,quotient a ht u, eq] at ix
  have n : F.r i ≠ (P i).size := fun e => by
    have := (a.base i hi).mpr e
    simp [ba] at this
  have lt := Nat.lt_of_le_of_ne (a.init i hi) n
  exact ⟨⟨sz.trans eq,ba,sg⟩,cr, (sz.trans eq) ▸ lt,ix⟩

theorem inputs (a : Alignment F P) (ht : t ∈ F.L) (s : Schedule F P t) :
    Inputs (partners F P t) P (P t) := by
  refine ⟨a.positive ht,a.dyadic ht,fun _ hi => a.dyadic (sub.subset hi),
    fun _ hi => overlap hi,fun _ hi _ _ eq => a.ordered ht (sub.subset hi) eq,
    ?_,?_,fun _ hu _ d hj => tree a ht s hu d hj⟩
  · intro d
    exact Nat.le_trans (Ordinary.total_sub sub _) (s.failed d)
  · intro u hu hj
    exact Nat.le_trans (Ordinary.total_sub sub _) (baseSources a ht hu hj)

theorem allowance (a : Alignment F P) (ht : t ∈ F.L) (s : Schedule F P t) :
    5*total (partners F P t) (fun i => halfCost (P t) (P i)) ≤ 36986*(P t).size :=
  Row.allowance (inputs a ht s) (F.lab t/(P t).size) (a.cell t ht)
    (Corners.bound (a.bounds ht sub (fun _ hi => overlap hi)) _ (a.cell t ht))

/-- Distinct left endpoints suffice to choose a deterministic priority.
Zero out the diagonal and every pair outside the active edge set. -/
def pay (P : α → Placed) (i j : α) :=
  if i = j then 0 else charge (P i).rect.left (P j).rect.left (P i) (P j)

structure Split (F : Family α) (P : α → Placed) (p : α → α → Nat) : Prop where
  exactUnit : ∀ i ∈ F.L, ∀ j ∈ F.L, i ≠ j → ActivePair (P i) (P j) → p i j + p j i = 2
  zero : ∀ i j, (i = j ∨ ¬ActivePair (P i) (P j)) → p i j = 0
  budget : ∀ t ∈ F.L, 5 * total F.L (p t) ≤ 36986*(P t).size

theorem selectMajorant {L : List α} {f g : α → Nat} {q : α → Prop}
    (le : ∀ i ∈ L, f i ≤ g i) (zero : ∀ i ∈ L, ¬q i → f i = 0) :
    total L f ≤ total (select L q) g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have tail := ih (fun j hj => le j (by simp [hj])) (fun j hj => zero j (by simp [hj]))
    rw [cons]
    by_cases h : q i
    · rw [show select (i::l) q = i::select l q by simp [select,List.filter_cons,h],cons]
      exact Nat.add_le_add (le i (by simp)) tail
    · rw [show select (i::l) q = select l q by simp [select,List.filter_cons,h],
        zero i (by simp) h,Nat.zero_add]
      exact tail

theorem totalCharge (a : Alignment F P)
    (rank : ∀ t ∈ F.L, ∀ i ∈ F.L, i ≠ t → RankedPair (F.R i) (F.R t))
    (s : ∀ t ∈ F.L, Schedule F P t) : Split F P (pay P) := by
  constructor
  · intro i hi j hj ne active
    have nd := (rank j hj i hi ne).1
    rw [← a.rect i hi,← a.rect j hj] at nd
    unfold pay
    rw [if_neg ne, if_neg (Ne.symm ne)]
    exact exactSplit nd active
  · intro i j bad
    unfold pay
    split
    · rfl
    · rename_i h
      exact inactiveZero _ _ (bad.resolve_left h)
  · intro t ht
    refine Nat.le_trans (Nat.mul_le_mul_left 5 ?_) (allowance a ht (s t ht))
    unfold partners
    apply selectMajorant
    · intro i hi
      unfold pay
      split
      · exact Nat.zero_le _
      · exact chargeBound _ _ (a.labelled ht) (a.labelled hi) (a.strict ht hi) (a.strict hi ht)
    · intro i _ no
      unfold pay
      split
      · rfl
      · exact inactiveZero _ _ (fun h => no h.symm.2.1)

/-- Monotonicity for subfamilies in an arbitrary new order. -/
theorem subsetTotal {l m : List α} (nd : l.Nodup) (incl : l ⊆ m) (f : α → Nat) :
    total l f ≤ total m f := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    have mem := incl (List.mem_cons_self ..)
    have rest : l ⊆ m.erase i := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (incl (List.mem_cons_of_mem i hj))
    have rem : f i + total (m.erase i) f = total m f := by
      clear incl rest
      induction m with
      | nil => contradiction
      | cons j m step =>
        by_cases eq : i = j
        · subst i
          simp
        · rw [List.erase_cons_tail (by simp [Ne.symm eq]), cons,cons]
          have := step ((List.mem_cons.mp mem).resolve_left eq)
          omega
    rw [cons,← rem]
    exact Nat.add_le_add_left (ih nd' rest) _

theorem row (a : Alignment F P) (ht : t ∈ F.L) (s : Schedule F P t)
    (m : List α) (nd : m.Nodup) (incl : m ⊆ F.L)
    (ov : ∀ i ∈ m, Overlap (P i) (P t)) :
    5*Ordinary.total m (Ordinary.localHalf P t) ≤ 36986*(P t).size := by
  refine Nat.le_trans (Nat.mul_le_mul_left 5 ?_) (allowance a ht s)
  have le : m ⊆ partners F P t := fun i hi => member.mpr ⟨incl hi, ov i hi⟩
  refine Nat.le_trans ?_ (subsetTotal nd le _)
  apply Ordinary.total_mono
  intro j _
  unfold Ordinary.localHalf
  split <;> omega

theorem tie (a : Alignment F P) (hi : i ∈ F.L) (ht : t ∈ F.L)
    (eq : (P i).size = (P t).size) (ov : Overlap (P i) (P t)) :
    OrderAtTie (P i) (P t) :=
  orderAtTieOfLabels eq ov (a.labelled hi) (a.labelled ht) (a.strict hi ht) (a.strict ht hi)

end
end ColoringRectangles.Lemma12
