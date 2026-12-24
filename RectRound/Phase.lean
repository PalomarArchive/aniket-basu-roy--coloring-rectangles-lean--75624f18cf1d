module

public import RectRound.RateColor

@[expose] public section

/-!
# Composing rate vectors into a finite rational schedule

The clock stops at the first completion. A simultaneous tie can remove
several vertices. The active set strictly decreases at every phase, so
the schedule contains at most one phase per original rectangle.
-/

open Finset ColoringRectangles.Compression
open scoped Classical
noncomputable section
namespace RectRound

variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α)

/-- Every residual family admits nonnegative rates that cover all its
horizontal slices and are tight at a slice of each positive-rate member. -/
def Ready : Prop :=
  ∀ U : Vertices n, ∃ w : Fin n → ℚ,
    (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < w i → i ∈ U) ∧
    (∀ i ∈ U, 0 < w i → ∃ y, (R i).bottom ≤ y ∧ y ≤ (R i).top ∧
      (∑ j ∈ U, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ≤ 1) ∧
    (∀ i ∈ U, ∀ y, (R i).bottom ≤ y ∧ y ≤ (R i).top →
      1 ≤ ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0)

namespace Phase

/-- Fixed-cost coloring of a single rate vector, independent of the choice
of its support. Empty classes of positive weight are allowed. -/
def Colored (c : ℚ) (w : Fin n → ℚ) :=
  ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
    d ≤ n + 1 ∧ (∀ k, Indep (points R) (S k)) ∧ (∀ k, 0 ≤ a k) ∧
    (∑ k, a k) = c ∧ (∀ v, (∑ k, if v ∈ S k then a k else 0) = w v)

def Oracle (c : ℚ) :=
  ∀ U : Vertices n, ∃ w : Fin n → ℚ,
    (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < w i → i ∈ U) ∧
    (∀ i ∈ U, ∀ y, (R i).bottom ≤ y ∧ y ≤ (R i).top →
      1 ≤ ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) ∧
    Colored R c w

theorem tight_oracle (hr : Ready R) : Oracle R 6 := by
  intro U
  obtain ⟨w,nn,supp,tight,cover⟩ := hr U
  obtain ⟨d,S,a,num,_,sep,an,tot,cov⟩ := rateColor R U w nn supp tight
  have small : U.card ≤ n := by simpa using card_le_univ U
  exact ⟨w,nn,supp,cover,d,S,a,num.trans (Nat.add_le_add_right small 1),sep,an,tot,cov⟩

variable {R} {w z : Fin n → ℚ} {c δ : ℚ} {U : Vertices n}

private theorem scale (h : Colored R c w) (pos : 0 < δ) :
    Colored R (c * δ) (fun v => δ * w v) := by
  obtain ⟨d,S,a,num,sep,an,tot,cov⟩ := h
  refine ⟨d,S,fun k => δ * a k,num,sep,fun k => mul_nonneg pos.le (an k),?_,?_⟩
  · rw [← mul_sum,tot,mul_comm]
  · intro v
    simpa only [mul_sum,mul_ite,mul_zero] using congrArg (δ * ·) (cov v)

/-- Stop at the minimum ratio of remaining demand to positive rate. -/
theorem until_first
    (zn : ∀ v, 0 ≤ z v) (active : ∀ v, 0 < z v ↔ v ∈ U) (ne : U.Nonempty)
    (nn : ∀ i, 0 ≤ w i) (supp : ∀ i, 0 < w i → i ∈ U)
    (cover : ∀ i ∈ U, ∀ y, (R i).bottom ≤ y ∧ y ≤ (R i).top →
      1 ≤ ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0) :
    ∃ δ : ℚ, 0 < δ ∧ (∀ v, δ * w v ≤ z v) ∧
      ∃ b ∈ U, 0 < w b ∧ δ * w b = z b := by
  let P := U.filter fun j => 0 < w j
  have hp : P.Nonempty := by
    obtain ⟨i,hi⟩ := ne
    have h := cover i hi (R i).bottom ⟨le_rfl,(R i).heightOK⟩
    by_contra hn
    have zero (j : Fin n) : w j ≤ 0 :=
      le_of_not_gt fun hj => hn ⟨j,mem_filter.mpr ⟨supp j hj,hj⟩⟩
    have bad : (1 : ℚ) ≤ 0 := h.trans (sum_nonpos fun j _ => by
      split; exact zero j; exact le_rfl)
    norm_num at bad
  obtain ⟨b,hb,minb⟩ := P.exists_min_image (fun v => z v / w v) hp
  obtain ⟨ub,wb⟩ := mem_filter.mp hb
  refine ⟨z b / w b,div_pos ((active b).mpr ub) wb,?_,b,ub,wb,div_mul_cancel₀ _ wb.ne'⟩
  intro v
  rcases (nn v).eq_or_lt with hz|hw
  · rw [← hz,mul_zero]
    exact zn v
  · exact (le_div_iff₀ hw).mp (minb v (mem_filter.mpr ⟨supp v hw,hw⟩))

theorem scaled_cover
    (cover : ∀ i ∈ U, ∀ y, (R i).bottom ≤ y ∧ y ≤ (R i).top →
      1 ≤ ∑ j : Fin n, if (∃ x, (R i).atPoint x y ∧ (R j).atPoint x y) then w j else 0)
    (pos : 0 < δ) {v : Fin n} (hv : v ∈ U)
    (y : α) (hy : (R v).bottom ≤ y ∧ y ≤ (R v).top) :
    δ ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y) then δ * w u else 0 := by
  simpa only [mul_sum,mul_ite,mul_zero,mul_one] using
    mul_le_mul_of_nonneg_left (cover v hv y hy) pos.le

/-- The inductive invariant is exact service for any nonnegative rational
demand supported precisely on U. The earlier-slice inequality includes the
current phase and every phase in which the vertex still has work to do. -/
theorem residual (hr : Oracle R c)
    (zn : ∀ v, 0 ≤ z v) (active : ∀ v, 0 < z v ↔ v ∈ U) :
    ∃ (p : ℕ) (Δ : Fin p → ℚ) (load : Fin p → Fin n → ℚ),
      p ≤ U.card ∧ (∀ i, 0 < Δ i) ∧ (∀ i v, 0 ≤ load i v) ∧
      (∀ v, ∑ i, load i v = z v) ∧ (∀ i, ∃ v, 0 < load i v) ∧
      (∀ i j, i ≤ j → ∀ v, 0 < load j v → ∀ y, (R v).bottom ≤ y ∧ y ≤ (R v).top →
        Δ i ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y)
          then load i u else 0) ∧
      (∀ i, Colored R (c * Δ i) (load i)) := by
  induction U using Finset.strongInductionOn generalizing z with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with emp|ne
    · subst U
      refine ⟨0,Fin.elim0,Fin.elim0,le_rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,
        fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      intro v
      have eq := le_antisymm
        (le_of_not_gt fun h => by simpa using (active v).mp h) (zn v)
      simp [eq]
    obtain ⟨w,nn,supp,cover,col⟩ := hr U
    obtain ⟨δ,pos,fits,b,hb,wb,eq⟩ := until_first zn active ne nn supp cover
    let z' (v : Fin n) := z v - δ * w v
    let V := U.filter fun v => 0 < z' v
    have zn' (v : Fin n) : 0 ≤ z' v := sub_nonneg.mpr (fits v)
    have sub : V ⊆ U := filter_subset _ _
    have strict : V ⊂ U := by
      refine ⟨sub, fun h => ?_⟩
      have h0 := (mem_filter.mp (h hb)).2
      simp [z',eq] at h0
    have active' (v : Fin n) : 0 < z' v ↔ v ∈ V := by
      refine ⟨fun h => mem_filter.mpr ⟨(active v).mp ?_,h⟩, fun h => (mem_filter.mp h).2⟩
      exact h.trans_le (sub_le_self _ (mul_nonneg pos.le (nn v)))
    obtain ⟨p,Δ,L,num,dp,ln,serve,used,cov,cols⟩ := ih V strict zn' active'
    have live (j : Fin p) (v : Fin n) (h : 0 < L j v) : v ∈ U := by
      apply sub
      apply (active' v).mp
      rw [← serve]
      exact h.trans_le (single_le_sum (fun i _ => ln i v) (mem_univ j))
    let Δ' : Fin (p+1) → ℚ := Fin.cons (α := fun _ => ℚ) δ Δ
    let L' : Fin (p+1) → Fin n → ℚ :=
      Fin.cons (α := fun _ => Fin n → ℚ) (fun v => δ * w v) L
    refine ⟨p+1,Δ',L',?_,?_,?_,?_,?_,?_,?_⟩
    · exact Nat.succ_le_of_lt (num.trans_lt (card_lt_card strict))
    · intro i
      cases i using Fin.cases with
      | zero => exact pos
      | succ i => exact dp i
    · intro i
      cases i using Fin.cases with
      | zero => exact fun v => mul_nonneg pos.le (nn v)
      | succ i => exact ln i
    · intro v
      rw [Fin.sum_univ_succ]
      simp only [L',Fin.cons_zero,Fin.cons_succ,serve,z']
      exact add_sub_cancel _ _
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨b,mul_pos pos wb⟩
      | succ i => exact used i
    · intro i j hij v hv y hy
      cases i using Fin.cases with
      | zero =>
        have mem : v ∈ U := by
          cases j using Fin.cases with
          | zero =>
            apply supp
            exact pos_of_mul_pos_right hv pos.le
          | succ j => exact live j v hv
        exact scaled_cover cover pos mem y hy
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge hij (Fin.succ_pos i)).elim
        | succ j => exact cov i j (Fin.succ_le_succ_iff.mp hij) v hv y hy
    · intro i
      cases i using Fin.cases with
      | zero => exact scale col pos
      | succ i => exact cols i

theorem schedule (hr : Oracle R c) :
    ∃ (p : ℕ) (Δ : Fin p → ℚ) (load : Fin p → Fin n → ℚ),
      p ≤ n ∧ (∀ i, 0 < Δ i) ∧ (∀ i v, 0 ≤ load i v) ∧
      (∀ v, ∑ i, load i v = 1) ∧ (∀ i, ∃ v, 0 < load i v) ∧
      (∀ i j, i ≤ j → ∀ v, 0 < load j v → ∀ y, (R v).bottom ≤ y ∧ y ≤ (R v).top →
        Δ i ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y)
          then load i u else 0) ∧
      (∀ i, Colored R (c * Δ i) (load i)) := by
  simpa only [card_univ,Fintype.card_fin] using
    residual (z := fun _ => 1) (U := univ) hr (fun _ => zero_le_one) (fun _ => by simp)

end Phase

theorem make_schedule (hr : Ready R) :
    ∃ (p : ℕ) (Δ : Fin p → ℚ) (load : Fin p → Fin n → ℚ),
      p ≤ n ∧ (∀ i, 0 < Δ i) ∧ (∀ i v, 0 ≤ load i v) ∧
      (∀ v, ∑ i, load i v = 1) ∧ (∀ i, ∃ v, 0 < load i v) ∧
      (∀ i j, i ≤ j → ∀ v, 0 < load j v → ∀ y, (R v).bottom ≤ y ∧ y ≤ (R v).top →
        Δ i ≤ ∑ u : Fin n, if (∃ x, (R v).atPoint x y ∧ (R u).atPoint x y)
          then load i u else 0) ∧
      (∀ i, ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
        d ≤ n + 1 ∧ (∀ k, Indep (points R) (S k)) ∧ (∀ k, 0 ≤ a k) ∧
        (∑ k, a k) = 6 * Δ i ∧ (∀ v, (∑ k, if v ∈ S k then a k else 0) = load i v)) :=
  Phase.schedule (Phase.tight_oracle R hr)

end RectRound
