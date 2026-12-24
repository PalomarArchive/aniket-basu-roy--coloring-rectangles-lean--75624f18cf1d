module

public import RectRound.GrundyStep
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The First-Fit credit argument on a finite ordered set

Colors are numbered from zero. A block of color j means a contiguous
run of test positions covered by j. Every block must meet each earlier
color. This follows for interval Grundy colorings on the set of distinct
left endpoints, and this formulation also applies to a union of several
intervals carrying the same label.

The first color initializes the live set. Every later color gives one
credit update. The integer argument can choose a different surviving
position for each rational parameter.
-/
namespace RectRound
open Finset ColoringRectangles.Credit

namespace Grundy

variable {α : Type} [LinearOrder α] {S T : Finset α}
    {C : ℕ → α → Prop} [∀ i, DecidablePred (C i)] {m k : ℕ}

/-- Each block of a label still to be processed has a live representative. -/
def Live (S T : Finset α) (C : ℕ → α → Prop) (k m : ℕ) : Prop :=
  ∀ j < m, k ≤ j → ∀ x ∈ S, C j x → ∃ z ∈ T, Block S (C j) x z

/-- The witness of an intersection may already have been deleted. Approach
it through each of the two old live blocks to find representatives that
coincide or are consecutive. -/
theorem live_step (a b : ℕ)
    (earlier : ∀ j < m, ∀ x ∈ S, C j x → ∀ i < j, ∃ y ∈ S, C i y ∧ Block S (C j) x y)
    (sub : T ⊆ S) (live : Live S T C k m)
    {c : α → ℤ} (nn : ∀ x ∈ T, 0 ≤ c x) (hf : (T.filter (C k)).Nonempty) :
    Live S (prune T c (inc a b (S.card+2) T hf)) C (k+1) m := by
  intro j hj hkj x hx hcx
  obtain ⟨y,hy,hky,bxy⟩ := earlier j hj x hx hcx k hkj
  have hjy := bxy y hy (min_le_right _ _) (le_max_right _ _)
  obtain ⟨u,hu,byu⟩ := live j hj (by omega) y hy hjy
  obtain ⟨v,hv,byv⟩ := live k (by omega) le_rfl y hy hky
  obtain ⟨z,hz,lz,rz,bz⟩ := near_cut hu y
  obtain ⟨t,ht,lt,rt,bt⟩ := near_cut hv y
  have hit : t ∈ T.filter (C k) := mem_filter.mpr ⟨ht,byv t (sub ht) lt rt⟩
  have nz := (gain_near a b (S.card+2) (gap_cut hz ht bz bt)).trans
    (inc_ge _ _ _ _ hf z hit)
  exact ⟨z,mem_filter.mpr ⟨hz,add_nonneg (nn z hz) nz⟩, bxy.join (byu.shorten lz rz)⟩

/-- After the initial color and k updates, the history counts exactly the
colors at this position apart from the initial one. -/
theorem histories (a b : ℕ)
    (nonempty : ∀ j < m, ∃ x ∈ S, C j x)
    (earlier : ∀ j < m, ∀ x ∈ S, C j x → ∀ i < j, ∃ y ∈ S, C i y ∧ Block S (C j) x y)
    (k : ℕ) (hk : k < m) :
    ∃ (T : Finset α) (c : α → ℤ), T ⊆ S ∧ (∀ x ∈ T, 0 ≤ c x) ∧
      Live S T C (k+1) m ∧ T.Nonempty ∧
      ∀ x ∈ T, ∃ h, ((range (k+1)).filter fun i => C i x).card = h + 1 ∧
        History a b (S.card+2) k h (pot a b T x c) := by
  induction k with
  | zero =>
    refine ⟨S.filter (C 0), fun _ => 0, filter_subset _ _, fun _ _ => le_rfl, ?_, ?_, ?_⟩
    · intro j hj h0 x hx hcx
      obtain ⟨y,hy,hcy,bxy⟩ := earlier j hj x hx hcx 0 h0
      exact ⟨y,mem_filter.mpr ⟨hy,hcy⟩,bxy⟩
    · obtain ⟨x,hx,hcx⟩ := nonempty 0 hk
      exact ⟨x,mem_filter.mpr ⟨hx,hcx⟩⟩
    · intro x hx
      have h0 := (mem_filter.mp hx).2
      refine ⟨0, by rw [range_add_one,filter_insert,if_pos h0]; simp, ?_⟩
      simpa [pot,side,potential] using (History.start (a := a) (b := b) (N := S.card+2))
  | succ k ih =>
    obtain ⟨T,c,sub,nn,live,_,hist⟩ := ih (by omega)
    let F := T.filter (C (k+1))
    have hf : F.Nonempty := by
      obtain ⟨x,hx,hcx⟩ := nonempty (k+1) hk
      obtain ⟨z,hz,bxz⟩ := live _ hk le_rfl x hx hcx
      exact ⟨z,mem_filter.mpr ⟨hz,bxz z (sub hz) (min_le_right _ _) (le_max_right _ _)⟩⟩
    let δ := inc a b (S.card+2) T hf
    let U := prune T c δ
    refine ⟨U,fun x => c x + δ x,(prune_sub _ _ _).trans sub,
      fun x hx => (mem_filter.mp hx).2,live_step a b earlier sub live nn hf,?_,?_⟩
    · let x := hf.choose
      have hx : x ∈ F := hf.choose_spec
      have hxt := (mem_filter.mp hx).1
      have nx : 0 ≤ δ x := by
        unfold δ
        rw [inc_hit a b (S.card+2) T hf hx]
        exact Int.natCast_nonneg _
      exact ⟨x,mem_filter.mpr ⟨hxt,add_nonneg (nn x hxt) nx⟩⟩
    · intro x hx
      have hxt := (mem_filter.mp hx).1
      obtain ⟨h,count,past⟩ := hist x hxt
      refine ⟨h + (if x ∈ F then 1 else 0),?_,
        past.step (stepRow a b sub hf (filter_subset _ _) hx)⟩
      rw [range_add_one,filter_insert]
      by_cases hcx : C (k+1) x
      · simp [F,hxt,hcx,card_insert_of_notMem,count]
      · simp [F,hxt,hcx,count]

theorem integer_bound (hm : 0 < m) (w : ℕ)
    (nonempty : ∀ j < m, ∃ x ∈ S, C j x)
    (earlier : ∀ j < m, ∀ x ∈ S, C j x → ∀ i < j, ∃ y ∈ S, C i y ∧ Block S (C j) x y)
    (depth : ∀ x ∈ S, ((range m).filter fun j => C j x).card ≤ w) :
    (m-1-3*(w-1))*(m-1-3*(w-1)) ≤ 8*(w-1)*(w-1) := by
  apply creditBoundAtMaximum
  intro a b _ _
  obtain ⟨T,c,sub,nn,_,hne,hist⟩ := histories a b nonempty earlier (m-1) (by omega)
  obtain ⟨x,hx,mx⟩ := T.exists_max_image c hne
  obtain ⟨h,count,past⟩ := hist x hx
  have bound (d : Bool) : side T x d c ≤ c x :=
    (side_bounds T x d c (l := 0) ⟨le_rfl,nn x hx⟩ fun y hy => ⟨nn y hy,mx y hy⟩).2
  refine ⟨S.card+2,h,c x,side T x true c,side T x false c,past,
    nn x hx,bound true,bound false,?_⟩
  rw [Nat.sub_add_cancel hm] at count
  have := depth x (sub hx)
  omega

/-- Convert the optimized integer estimate to the exact real coefficient. -/
theorem real_bound (t w : ℕ) (h : (t-3*w)*(t-3*w) ≤ 8*w*w) :
    (t : ℝ) ≤ (3 + 2 * Real.sqrt 2) * w := by
  have eq : (2 * Real.sqrt 2 * (w : ℝ))^2 = 8 * w * (w : ℝ) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hb : (↑(t-3*w : ℕ) : ℝ)^2 ≤ (2 * Real.sqrt 2 * (w : ℝ))^2 := by
    rw [eq,pow_two]
    exact_mod_cast h
  have hs := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)] at hs
  have ht : (t:ℝ) ≤ 3 * (w:ℝ) + ↑(t-3*w : ℕ) := by
    exact_mod_cast (show t ≤ 3*w + (t-3*w) by omega)
  linarith
end Grundy

variable {α : Type} [LinearOrder α] (S : Finset α) (covers : ℕ → α → Prop)
    [∀ i, DecidablePred (covers i)] (m w : ℕ)
    (nonempty : ∀ j < m, ∃ x ∈ S, covers j x)
    (earlier : ∀ j < m, ∀ x ∈ S, covers j x → ∀ i < j,
      ∃ y ∈ S, covers i y ∧ ∀ z ∈ S, min x y ≤ z → z ≤ max x y → covers j z)
    (depth : ∀ x ∈ S, ((range m).filter fun j => covers j x).card ≤ w)

include nonempty earlier depth

/-- Sharp additive form of the interval First-Fit estimate. -/
theorem grundy_bound_nonempty (hm : 0 < m) :
    (m : ℝ) ≤ 1 + (3 + 2 * Real.sqrt 2) * ((w : ℝ) - 1) := by
  have hw : 1 ≤ w := by
    obtain ⟨x,hx,hcx⟩ := nonempty 0 hm
    exact (card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr hm,hcx⟩⟩).trans_le (depth x hx)
  have h := Grundy.real_bound _ _ (Grundy.integer_bound hm w nonempty earlier depth)
  rw [Nat.cast_sub hm,Nat.cast_sub hw,Nat.cast_one] at h
  linarith

/-- Homogeneous estimate, also valid for the empty coloring. -/
theorem grundy_bound : (m : ℝ) ≤ (3 + 2 * Real.sqrt 2) * (w : ℝ) := by
  by_cases hm : 0 < m
  · have h := grundy_bound_nonempty S covers m w nonempty earlier depth hm
    linarith [Real.sqrt_nonneg 2]
  · rw [show m = 0 by omega,Nat.cast_zero]
    positivity

end RectRound
