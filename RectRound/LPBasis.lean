module

public import RectRound.LPVertex
public import RectRound.BasicBits

@[expose] public section

/-!
# Selecting a basic rational rate vector

Starting with singleton rows, exchange one row at a time for a tight row.
A right inverse is carried explicitly through these exchanges. At the end
the selected incidence matrix is nonsingular and all right sides are integral.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
noncomputable section
namespace RectRound.LP
variable {n : ℕ} {α : Type} [LinearOrder α]
namespace Vertex

private def Dual (A : Fin n → Row n) (d : Fin n → Fin n → ℚ) :=
  ∀ i k, ∑ j ∈ (A i).set, d k j = if i = k then 1 else 0

private theorem exchange {A : Fin n → Row n} {d : Fin n → Fin n → ℚ}
    (dual : Dual A d) (i : Fin n) (r : Row n) (pivot : ∑ j ∈ r.set, d i j ≠ 0) :
    ∃ e, Dual (fun k => if k = i then r else A k) e := by
  let c := fun k => ∑ j ∈ r.set, d k j
  have hp : c i ≠ 0 := pivot
  let e := fun k j => if k = i then (c i)⁻¹ * d i j
    else d k j - (c k / c i) * d i j
  refine ⟨e,?_⟩
  intro k b
  by_cases hk : k = i
  · subst k
    by_cases hb : b = i
    · subst b
      simp only [e,if_pos rfl,← mul_sum]
      exact inv_mul_cancel₀ hp
    · simp only [e,if_pos rfl,if_neg hb,if_neg (Ne.symm hb),sum_sub_distrib,← mul_sum]
      change c b - c b / c i * c i = 0
      rw [div_mul_cancel₀ _ hp,sub_self]
  · by_cases hb : b = i
    · subst b
      simp only [e,if_pos rfl,if_neg hk,← mul_sum,dual k i,mul_zero]
    · simp only [e,if_neg hk,if_neg hb,sum_sub_distrib,← mul_sum,dual k b,dual k i,
        mul_zero,sub_zero]

private theorem select (T : Finset (Row n))
    (sep : ∀ d : Fin n → ℚ, d ≠ 0 → ∃ r ∈ T, ∑ j ∈ r.set, d j ≠ 0)
    (I : Vertices n) :
    ∃ A d, Dual A d ∧ ∀ i ∈ I, A i ∈ T := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun i => ⟨{i},1,true⟩,fun k j => if j = k then 1 else 0,by simp only [Dual,sum_singleton,implies_true],by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A,d,h,hA⟩ := ih
    have ne : d i ≠ 0 := by
      intro hz
      have he := h i i
      simp [hz] at he
    obtain ⟨r,hr,hp⟩ := sep (d i) ne
    obtain ⟨e,he⟩ := exchange h i r hp
    refine ⟨_,e,he,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simpa only [if_pos rfl]
    · rw [if_neg (show k ≠ i from fun eq => hi (eq ▸ hk))]
      exact hA k hk

private def inc (A : Fin n → Row n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j ∈ (A i).set then 1 else 0

private theorem sum_inc (A : Fin n → Row n) (i : Fin n) (f : Fin n → ℚ) :
    (∑ j : Fin n, ((inc A i j : ℤ) : ℚ) * f j) = ∑ j ∈ (A i).set, f j := by
  simp [inc,ite_mul,sum_ite_mem]

private theorem det_ne {A : Fin n → Row n} {d : Fin n → Fin n → ℚ}
    (dual : Dual A d) : (inc A).det ≠ 0 := by
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => d j i
  let f := Int.castRingHom ℚ
  have he : f.mapMatrix (inc A) * D = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (sum_inc A i (d j)).trans (dual i j)
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, ← f.map_det,Matrix.det_one] at h
  intro bad
  rw [bad,map_zero,zero_mul] at h
  exact zero_ne_one h

theorem basic (F : Finset (Row n)) (w : Fin n → ℚ) (hw : Solves F w)
    (unit : ∀ i, (⟨{i},1,true⟩ : Row n) ∈ F) :
    ∃ z, Solves F z ∧ ∃ (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.det ≠ 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).mulVec z = fun i => (b i : ℚ) := by
  obtain ⟨z,hz,sep⟩ := maximal_vertex hw unit
  obtain ⟨A,d,dual,hA⟩ := select _ sep univ
  refine ⟨z,hz,inc A,(fun i => (A i).b),?_,det_ne dual,?_⟩
  · intro i j
    by_cases h : j ∈ (A i).set <;> simp [inc,h]
  · funext i
    have e := (mem_filter.mp (hA i (mem_univ _))).2
    refine (sum_inc A i z).trans ?_
    cases h : (A i).upper <;> simpa [Row.lhs,Row.rhs,h] using e

end Vertex

variable (R : Fin n → Rect α) (U : Vertices n)

/-- Every nonempty finite rate polytope has a solution determined by a
nonsingular square 0/1 system with an integral right side. -/
theorem exists_basic (hf : ∃ v, FiniteRates R U v) :
    ∃ w, FiniteRates R U w ∧ ∃ (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.det ≠ 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).mulVec w = fun i => (b i : ℚ) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw,hb⟩ := Vertex.basic (Vertex.rows R U) v
    ((Vertex.rows_iff R U v).mpr hv) (Vertex.unit_row R U)
  exact ⟨w,(Vertex.rows_iff R U w).mp hw,hb⟩

/-- The finite rate program always admits a common denominator of
polynomial bit length for densely ordered coordinates. -/
theorem exists_grid [DenselyOrdered α] (hr : Ready R) :
    ∃ w, FiniteRates R U w ∧ ∃ D : ℕ, 0 < D ∧ D ≤ 2^(n*n) ∧
      ∀ i, PhaseBits.Grid D (w i) := by
  obtain ⟨w,hw,A,b,hs,hd,eq⟩ := exists_basic R U (exists_finite R hr U)
  exact ⟨w,hw,PhaseBits.basic_grid_01 A b w hs hd eq hw.nn⟩

end RectRound.LP
