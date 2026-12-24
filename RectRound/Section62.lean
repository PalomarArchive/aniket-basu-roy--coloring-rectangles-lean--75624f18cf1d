module

public import RectRound.Oracle
public import RectRound.Runs
public import RectRound.Horizon
public import RectRound.ExplicitBound

@[expose] public section

/-! Section 6.2. The oracle sees rational weights. All trials have integral
length, and their minimum is independent of the fractional optimum. -/
namespace RectRound
open Finset
noncomputable section
variable {n : ℕ} {J : Type} [Fintype J] {C : J → Vertices n}
variable (cov : Spans C) (O : Packing C (201/100))

def beta : ℝ := 2^30 - 1
def scale (t : ℕ) : ℝ := (201/100) * (t / 53 : ℝ)
def base (t i : ℕ) := horizon beta (scale t) (t-i-1)

theorem beta_nonneg : 0 ≤ beta := by norm_num [beta]
theorem scale_one {t : ℕ} (ht : 53 ≤ t) : 1 ≤ scale t := by
  have h : (53 : ℝ) ≤ t := by exact_mod_cast ht
  unfold scale
  linarith

theorem base_rat (t i : ℕ) : ∃ q : ℚ, (q:ℝ) = base t i := by
  refine ⟨1 + (2^30-1)*(1-1/((201/100)*(t/53 : ℚ)))^(t-i-1),?_⟩
  unfold base horizon beta scale
  push_cast
  rfl

def tariff (C : J → Vertices n) (t i : ℕ) (U : Vertices n) (j : J) :=
  base t i ^ (size C U j - 1)

def explicitPick (O : Packing C (201/100)) (t i : ℕ) (U : Vertices n) :=
  O.pick U (weight C (tariff C t i U))

include cov in
theorem explicit_spec {t : ℕ} (ht : 53 ≤ t) (i : ℕ) (U : Vertices n) :
    Valid C U (explicitPick O t i U) ∧
    (∑ j, (size C U j : ℝ) * base t i ^ (size C U j - 1)) ≤
      (201/100 * chi C) *
        ∑ j, (size C (explicitPick O t i U) j : ℝ) * base t i ^ (size C U j - 1) := by
  have ha : 0 < base t i := zero_lt_one.trans_le
    (horizon_one beta_nonneg (scale_one ht) _)
  obtain ⟨q,hq⟩ := base_rat t i
  obtain ⟨hu,hp⟩ := weight_spec (p := tariff C t i U) cov
    (fun j => pow_pos ha _) (fun j => ⟨q ^ (size C U j - 1), by simp [tariff,hq]⟩)
  obtain ⟨s,a,h⟩ := O.spec U _ hu
  have g := ratio_gain (by norm_num : (0:ℝ) ≤ 201/100) U hu h
  rw [total_weight,total_weight] at g
  exact ⟨valid_of_ratio hp s a h, g⟩

def trial (cov : Spans C) (O : Packing C (201/100)) (t : ℕ) (ht : 53 ≤ t) : Run C :=
  Run.make (explicitPick O t) (fun i U => (explicit_spec cov O ht i U).1)

variable [Nonempty J] [NeZero n]

theorem trial_bound (hm : Fintype.card J ≤ n^2) (hn : 4 ≤ n)
    {t : ℕ} (ht : 53 ≤ t) (lo : 53 * chi C ≤ (t:ℝ)) (hi : (t:ℝ) ≤ 53 * chi C + 1) :
    (t:ℝ) + 9973 * (depth C ((trial cov O t ht).U t) : ℝ) <
      55 * chi C + 960 * Real.log n := by
  let b := trial cov O t ht
  let z := fun i => size C (b.U i)
  let ω := depth C univ
  have init (j : J) : z 0 j ≤ ω := by
    unfold z
    rw [b.start]
    exact size_le C univ j
  have gain (i : ℕ) (_ : i < t) :
      (∑ j, (z i j : ℝ) * base t i ^ (z i j - 1)) ≤ scale t *
        ∑ j, ((z i j : ℝ) - (z (i+1) j : ℝ)) * base t i ^ (z i j - 1) := by
    have ha : 0 < base t i := zero_lt_one.trans_le
      (horizon_one beta_nonneg (scale_one ht) _)
    simp only [z,b.drop]
    refine le_trans (explicit_spec cov O ht i (b.U i)).2 ?_
    apply mul_le_mul_of_nonneg_right
    · unfold scale
      linarith only [lo]
    · exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha.le _)
  obtain ⟨j,hj⟩ := depth_eq C (b.U t)
  have f := horizon_bound beta_nonneg (scale_one ht) t ω z init
    (fun i _ => b.hits i) gain j
  have eb : 1 + beta = (2:ℝ)^30 := by unfold beta; ring
  rw [eb] at f
  change ((2:ℝ)^30) ^ size C (b.U t) j ≤ _ at f
  rw [← hj] at f
  exact explicit_bound hn (by exact_mod_cast hm : (Fintype.card J:ℝ) ≤ (n:ℝ)^2)
    (chi_pos C cov) (depth_le_chi C) lo hi f


/-- The trial set does not require an estimate of χ_f. -/
def lengths (n : ℕ) := (range (53*n+1)).filter (fun t => 53 ≤ t)

theorem lengths_nonempty (n : ℕ) [NeZero n] : (lengths n).Nonempty := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨53, mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl⟩⟩

def trialCost (cov : Spans C) (O : Packing C (201/100)) (t : ℕ) :=
  if ht : 53 ≤ t then t + 9973 * depth C ((trial cov O t ht).U t) else n

def explicitCost (cov : Spans C) (O : Packing C (201/100)) :=
  if n < 4 then n
  else (lengths n).inf' (lengths_nonempty n) (trialCost cov O)

omit [Nonempty J] [NeZero n] [Fintype J] in
theorem trivial_colors (C : J → Vertices n) : Colors C univ n :=
  ⟨Fin.val, fun v _ => v.isLt, fun _ _ _ _ _ => Fin.ext⟩

omit [Nonempty J] in
theorem explicit_colors (hf : Finish C) : Colors C univ (explicitCost cov O) := by
  unfold explicitCost
  split
  · exact trivial_colors _
  obtain ⟨t,h,e⟩ := exists_mem_eq_inf' (lengths_nonempty n) (trialCost cov O)
  have ht := (mem_filter.mp h).2
  rw [e,trialCost,dif_pos ht]
  exact (trial cov O t ht).finish hf t

theorem explicit_cost_lt (hm : Fintype.card J ≤ n^2) :
    (explicitCost cov O : ℝ) < 55 * chi C + 960 * Real.log n := by
  have hx := chi_pos C cov
  unfold explicitCost
  split
  next hn =>
    have hs : (n:ℝ) < 4 := by exact_mod_cast hn
    linarith only [hs, hx, Real.log_natCast_nonneg n]
  next hn =>
    let t := ⌈53 * chi C⌉₊
    have lo : 53 * chi C ≤ (t:ℝ) := Nat.le_ceil _
    have hi : (t:ℝ) ≤ 53 * chi C + 1 :=
      (Nat.ceil_lt_add_one (by linarith only [hx] : 0 ≤ 53 * chi C)).le
    have ht : 53 ≤ t := by
      exact_mod_cast (show (53:ℝ) ≤ t by linarith only [lo,hx])
    have ht' : t ≤ 53*n := Nat.ceil_le.mpr (by
      push_cast
      linarith only [chi_le C])
    have hm' : t ∈ lengths n :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht'),ht⟩
    have h := inf'_le (trialCost cov O) hm'
    rw [trialCost,dif_pos ht] at h
    apply lt_of_le_of_lt _ (trial_bound cov O hm (by omega) ht lo hi)
    exact_mod_cast h

end
end RectRound
