module

public import RectRound.FiniteLP

@[expose] public section

/-!
# A maximal tight set in a finite system of incidence inequalities

Rows carry a subset of coordinates, a natural right side, and an orientation.
Maximize the number of tight rows over all rational solutions. If the tight
rows have a common nonzero null direction, move along it until a new row
is tight. A unit upper bound in every coordinate guarantees a stopping row
after a possible reversal of direction.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
namespace RectRound.LP.Vertex
variable {n : ℕ} {α : Type} [LinearOrder α]

structure Row (n : ℕ) where
  set : Vertices n
  b : ℕ
  upper : Bool
  deriving DecidableEq

def Row.lhs (r : Row n) (w : Fin n → ℚ) : ℚ :=
  if r.upper then ∑ j ∈ r.set, w j else -(∑ j ∈ r.set, w j)

def Row.rhs (r : Row n) : ℚ := if r.upper then r.b else -(r.b : ℚ)

def Solves (F : Finset (Row n)) (w : Fin n → ℚ) := ∀ r ∈ F, r.lhs w ≤ r.rhs

def active (F : Finset (Row n)) (w : Fin n → ℚ) :=
  F.filter fun r => r.lhs w = r.rhs

def rows (R : Fin n → Rect α) (U : Vertices n) : Finset (Row n) :=
  ((univ.image fun i => (⟨{i},0,false⟩ : Row n)) ∪
    (univ.image fun i => ⟨{i},1,true⟩)) ∪
  (((univ \ minimal R U).image fun i => ⟨{i},0,true⟩) ∪
    ((lowRows R U).image fun A => ⟨A,1,false⟩) ∪
    ((highRows R).image fun A => ⟨A,2,true⟩))

theorem rows_iff (R : Fin n → Rect α) (U : Vertices n) (w : Fin n → ℚ) :
    Solves (rows R U) w ↔ FiniteRates R U w := by
  have form : Solves (rows R U) w ↔
      ((∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1)) ∧
      (((∀ i ∉ minimal R U, w i ≤ 0) ∧ (∀ A ∈ lowRows R U, 1 ≤ ∑ j ∈ A, w j)) ∧
        (∀ A ∈ highRows R, (∑ j ∈ A, w j) ≤ 2)) := by
    simp only [Solves,rows,Finset.forall_mem_union,Finset.forall_mem_image]
    simp [Row.lhs,Row.rhs]
  rw [form]
  constructor
  · rintro ⟨⟨nn,sm⟩,⟨neg,cov⟩,pt⟩
    exact ⟨nn,sm,fun i hi => le_antisymm (neg i hi) (nn i),cov,pt⟩
  · intro h
    exact ⟨⟨h.nn,h.small⟩,⟨fun i hi => (h.zero i hi).le,h.cover⟩,h.point⟩

theorem unit_row (R : Fin n → Rect α) (U : Vertices n) (i : Fin n) :
    (⟨{i},1,true⟩ : Row n) ∈ rows R U :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

private theorem update (r : Row n) (w d : Fin n → ℚ) (t : ℚ) :
    r.lhs (fun i => w i + t * d i) = r.lhs w + t * r.lhs d := by
  unfold Row.lhs
  split
  · rw [sum_add_distrib,←mul_sum]
  · rw [sum_add_distrib,←mul_sum,neg_add,mul_neg]

variable {F : Finset (Row n)} {w d : Fin n → ℚ}

private theorem improve (hw : Solves F w)
    (zero : ∀ r ∈ active F w, r.lhs d = 0) (positive : ∃ r ∈ F, 0 < r.lhs d) :
    ∃ z, Solves F z ∧ (active F w).card < (active F z).card := by
  let P := F.filter fun r => 0 < r.lhs d
  have hp : P.Nonempty := by
    obtain ⟨r,hr,h⟩ := positive
    exact ⟨r,mem_filter.mpr ⟨hr,h⟩⟩
  obtain ⟨a,ha,hmin⟩ := P.exists_min_image (fun r => (r.rhs - r.lhs w) / r.lhs d) hp
  obtain ⟨af,ap⟩ := mem_filter.mp ha
  let t := (a.rhs - a.lhs w) / a.lhs d
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hw a af)) ap.le
  let z := fun i => w i + t * d i
  refine ⟨z,?_,card_lt_card ⟨?_,?_⟩⟩
  · intro r hr
    rw [show r.lhs z = _ from update r w d t]
    by_cases h : 0 < r.lhs d
    · have le : t * r.lhs d ≤ r.rhs - r.lhs w :=
        (le_div_iff₀ h).mp (hmin r (mem_filter.mpr ⟨hr,h⟩))
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h))).trans
        (hw r hr)
  · intro r hr
    obtain ⟨rf,re⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨rf,?_⟩
    rw [show r.lhs z = _ from update r w d t,zero r hr,mul_zero,add_zero,re]
  · intro sub
    have az : a.lhs z = a.rhs := by
      rw [show a.lhs z = _ from update a w d t]
      unfold t
      rw [div_mul_cancel₀ _ ap.ne']
      ring
    exact ap.ne' (zero a (sub (mem_filter.mpr ⟨af,az⟩)))

private theorem max_active (hw : Solves F w) :
    ∃ z, Solves F z ∧ ∀ v, Solves F v → (active F v).card ≤ (active F z).card := by
  let A := (range (F.card + 1)).filter fun k => ∃ v, Solves F v ∧ (active F v).card = k
  have mem {v : Fin n → ℚ} (hv : Solves F v) : (active F v).card ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)),v,hv,rfl⟩
  obtain ⟨k,hk,hmax⟩ := A.exists_max_image id ⟨_,mem hw⟩
  obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hk).2
  exact ⟨z,hz,fun v hv => hmax _ (mem hv)⟩

theorem maximal_vertex (hw : Solves F w)
    (unit : ∀ i, (⟨{i},1,true⟩ : Row n) ∈ F) :
    ∃ z, Solves F z ∧ ∀ d : Fin n → ℚ, d ≠ 0 →
      ∃ r ∈ active F z, (∑ j ∈ r.set, d j) ≠ 0 := by
  obtain ⟨z,hz,hmax⟩ := max_active hw
  refine ⟨z,hz,?_⟩
  intro d hd
  by_contra! hzero
  have bad {e : Fin n → ℚ} (he : ∀ r ∈ active F z, (∑ j ∈ r.set, e j) = 0)
      {i : Fin n} (hi : 0 < e i) : False := by
    have zero : ∀ r ∈ active F z, r.lhs e = 0 := by
      intro r hr
      simp [Row.lhs,he r hr]
    have pos : ∃ r ∈ F, 0 < r.lhs e := ⟨_,unit i,by simpa [Row.lhs]⟩
    obtain ⟨v,hv,lt⟩ := improve hz zero pos
    exact (not_le_of_gt lt) (hmax v hv)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  rcases lt_or_gt_of_ne hi with hn|hp
  · exact bad (e := fun j => -d j) (by intro r hr; simp [sum_neg_distrib,hzero r hr])
      (neg_pos.mpr hn)
  · exact bad hzero hp

end RectRound.LP.Vertex
