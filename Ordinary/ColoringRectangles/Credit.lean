module

public import Std

@[expose] public section

/-!
# The arithmetic of the interval credit argument

Work first with any rational q = a/b in (0,1). Let N bound the distances
used in a run and put S = b^N. Credits are scaled by S and potentials by
a*b*S. The penalty at distance n+1 is (q + ... + q^n)*S.
At the end, optimizing over rational choices gives the exact irrational
bound in squared form, with no floating-point arithmetic or limits.

The geometry of the live list is external. A History records the three
local update inequalities along a position surviving to the last row.
-/
namespace ColoringRectangles.Credit

def penalty (a b N : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => penalty a b N n + a^(n+1) * b^(N-(n+1))

theorem penaltyMono (a b N i j : Nat) (h : i ≤ j) :
    penalty a b N i ≤ penalty a b N j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact Nat.le_refl _
    · have ht := ih (by omega)
      rw [penalty]
      omega

theorem penaltyRec (a b N n : Nat) (h : n < N) :
    b * penalty a b N (n+1) = a * (b^N + penalty a b N n) := by
  induction n with
  | zero =>
    have hpow : b^N = b^(N-1) * b := by
      rw [← Nat.pow_succ, show Nat.succ (N-1) = N by omega]
    simp only [penalty, Nat.pow_one, Nat.zero_add, Nat.add_zero]
    rw [hpow]
    ac_rfl
  | succ n ih =>
    have hpow : b^(N-(n+1)) = b^(N-(n+2)) * b := by
      rw [← Nat.pow_succ, show Nat.succ (N-(n+2)) = N-(n+1) by omega]
    rw [penalty, Nat.mul_add, ih (by omega), penalty,
        ← Nat.add_assoc, Nat.mul_add a (b^N + _), hpow, Nat.pow_succ a (n+1)]
    ac_rfl

/-- The consecutive-distance potential identity after clearing denominators. -/
theorem runIdentity (a b N n : Nat) (hab : a ≤ b) (h : n+1 < N) :
    (a*a + b*b) * penalty a b N (n+1) =
      a*b * (penalty a b N n + penalty a b N (n+1+1)) + a*(b-a)*b^N := by
  have h₁ := congrArg (fun v => b * v) (penaltyRec a b N n (by omega))
  have h₂ := congrArg (fun v => a * v) (penaltyRec a b N (n+1) h)
  have h₃ := congrArg (fun v => a * v * b^N) (Nat.sub_add_cancel hab)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h₁ h₂ h₃ ⊢
  omega

private theorem combined (a b N : Nat) (hab : a ≤ b) :
    (a*a+b*b)*b^N + a*(b-a)*b^N = b*(a+b)*b^N := by
  have h₁ := congrArg (fun v => a * v * b^N) (Nat.sub_add_cancel hab)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h₁ ⊢
  omega

/-- A row records the step of a surviving entry. P and Q are its scaled
potentials just before and just after. Q may decrease when a neighbor is
deleted. Neighbor increments are named l and r up to swapping the sides. -/
inductive Row (a b N : Nat) : Int → Int → Nat → Prop where
  | hit (P Q l r : Int) (hl : 0 ≤ l) (hr : 0 ≤ r)
      (step : Q ≤ P + ↑((a*a+b*b)*b^N) - ↑(a*b)*(l+r)) : Row a b N P Q 1
  | nextTo (P Q l r : Int) (hn : 0 < N)
      (hl : ↑(b^N) ≤ l) (hr : -↑(penalty a b N 1) ≤ r)
      (step : Q ≤ P - ↑(a*b)*(l+r)) : Row a b N P Q 0
  | far (P Q l r : Int) (n : Nat) (hn : n+1 < N)
      (hl : -↑(penalty a b N n) ≤ l) (hr : -↑(penalty a b N (n+1+1)) ≤ r)
      (step : Q ≤ P - ↑((a*a+b*b)*penalty a b N (n+1)) - ↑(a*b)*(l+r)) :
      Row a b N P Q 0

theorem rowBound {a b N hits : Nat} {P Q : Int}
    (hab : a ≤ b) (row : Row a b N P Q hits) :
    Q + ↑(a*(b-a)*b^N) ≤ P + ↑(hits * (b*(a+b)*b^N)) := by
  have hnat : (0 : Int) ≤ ↑(a*b) := Int.natCast_nonneg _
  cases row with
  | hit l r hl hr step =>
    have hlr := Int.mul_nonneg hnat (Int.add_nonneg hl hr)
    rw [Nat.one_mul, ← combined a b N hab, Int.natCast_add]
    omega
  | nextTo l r hn hl hr step =>
    have hg : a*b * penalty a b N 1 + a*(b-a)*b^N = a*b*b^N := by
      have h₁ := congrArg (fun v => a * v) (penaltyRec a b N 0 hn)
      have h₂ := congrArg (fun v => a * v * b^N) (Nat.sub_add_cancel hab)
      rw [show penalty a b N 0 = 0 from rfl, Nat.add_zero] at h₁
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h₁ h₂ ⊢
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hl hr) hnat
    rw [Int.mul_add, Int.mul_neg, ← Int.natCast_mul, ← Int.natCast_mul, ← hg, Int.natCast_add] at hmul
    rw [Nat.zero_mul]
    omega
  | far l r n hn hl hr step =>
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hl hr) hnat
    rw [← Int.neg_add, Int.mul_neg, ← Int.natCast_add, ← Int.natCast_mul] at hmul
    rw [runIdentity a b N n hab hn, Int.natCast_add] at step
    rw [Nat.zero_mul]
    omega

/-- Consecutive rows at one entry, with the number of updates and hits. -/
inductive History (a b N : Nat) : Nat → Nat → Int → Prop where
  | start : History a b N 0 0 0
  | step {t h k : Nat} {P Q : Int} (past : History a b N t h P)
      (row : Row a b N P Q k) : History a b N (t+1) (h+k) Q

theorem totalBound {a b N t h : Nat} {P : Int}
    (hab : a ≤ b) (hist : History a b N t h P) :
    P + ↑(t * (a*(b-a)*b^N)) ≤ ↑(h * (b*(a+b)*b^N)) := by
  induction hist with
  | start => simp
  | step past row ih =>
    have hrow := rowBound hab row
    simp only [Nat.add_mul, Nat.one_mul, Int.natCast_add]
    omega

/-- The number of updates t is m-1, and w bounds the hits, e.g. depth-1. -/
theorem rationalBound {a b N t h w : Nat} {P : Int}
    (ha : 0 < a) (hab : a < b) (hist : History a b N t h P)
    (last : 0 ≤ P) (hits : h ≤ w) :
    t * (a*(b-a)) ≤ w * (b*(a+b)) := by
  have ht := totalBound (Nat.le_of_lt hab) hist
  have hn : t * (a*(b-a)*b^N) ≤ h * (b*(a+b)*b^N) := by
    apply Int.ofNat_le.mp
    omega
  rw [← Nat.mul_assoc t, ← Nat.mul_assoc h] at hn
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right hn (Nat.pow_pos (by omega)))
    (Nat.mul_le_mul_right _ hits)

/-- A squared integer statement of t ≤ (3 + 2*sqrt(2))*w.
When t > 3*w use the rational q = (t-w)/(2*t) directly. -/
theorem optimalBound {t w : Nat}
    (bound : ∀ a b : Nat, 0 < a → a < b → t * (a*(b-a)) ≤ w * (b*(a+b))) :
    (t-3*w)*(t-3*w) ≤ 8*w*w := by
  by_cases h : t ≤ 3*w
  · rw [Nat.sub_eq_zero_of_le h]
    simp
  · let u := t-3*w
    have hu : 0 < u := by unfold u; omega
    have ht : t = 3*w + u := by unfold u; omega
    have hb := bound (2*w+u) (2*t) (by omega) (by omega)
    rw [show 2*t-(2*w+u) = 4*w+u by omega, show 2*w+u+2*t = 8*w+3*u by omega] at hb
    have hc : (2*w+u)*(4*w+u) ≤ w*2*(8*w+3*u) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
      exact Nat.le_trans (by rw [Nat.mul_comm _ t]; exact hb) (by apply Nat.le_of_eq; ac_rfl)
    change u*u ≤ 8*w*w
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hc ⊢
    rw [Nat.mul_left_comm w 4 w, Nat.mul_left_comm u 4 w, Nat.mul_comm u w,
        Nat.mul_left_comm w 2, Nat.mul_left_comm w 2, Nat.mul_left_comm w 8 w,
        Nat.mul_left_comm w 3 u] at hc
    omega

/-- The geometric part of the argument supplies a history for each q.
The surviving position, hit count, and distance bound may depend on q. -/
theorem creditBound (t w : Nat)
    (runs : ∀ a b : Nat, 0 < a → a < b →
      ∃ (N h : Nat) (P : Int), History a b N t h P ∧ 0 ≤ P ∧ h ≤ w) :
    (t-3*w)*(t-3*w) ≤ 8*w*w := by
  apply optimalBound
  intro a b ha hab
  obtain ⟨N, h, P, hist, last, hits⟩ := runs a b ha hab
  exact rationalBound ha hab hist last hits

/-- Clearing the factor a*b in v = q + 1/q. -/
def potential (a b : Nat) (u l r : Int) : Int :=
  ↑(a*a+b*b)*u - ↑(a*b)*(l+r)

/-- Replacing either provisional neighbor by one of greater credit
(for example a live neighbor replacing a deleted negative one)
cannot increase the tracked potential. -/
theorem replacement (a b : Nat) (u l r l' r' : Int) (hl : l ≤ l') (hr : r ≤ r') :
    potential a b u l' r' ≤ potential a b u l r := by
  have h := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hl hr)
    (Int.natCast_nonneg (a*b))
  unfold potential
  omega

/-- A nonnegative maximum-credit position has nonnegative potential. -/
theorem finalPotential (a b : Nat) (hab : a ≤ b) (u l r : Int)
    (hu : 0 ≤ u) (hl : l ≤ u) (hr : r ≤ u) :
    0 ≤ potential a b u l r := by
  have hnat : a*b+a*b ≤ a*a+b*b := by
    have h₁ := Nat.mul_le_mul_right (b-a) hab
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm b a] at h₁
    have h₂ := Nat.mul_le_mul_left a hab
    have h₃ := Nat.mul_le_mul_right b hab
    omega
  have hmax : 0 ≤ potential a b u u u := by
    have hmul := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hnat) hu
    rw [Int.natCast_add (a*b), Int.add_mul] at hmul
    unfold potential
    rw [Int.mul_add]
    omega
  exact Int.le_trans hmax (replacement a b u l r u u hl hr)

/-- Variant of creditBound using only terminal neighbor comparisons.
Missing neighbors have credit zero. -/
theorem creditBoundAtMaximum (t w : Nat)
    (runs : ∀ a b : Nat, 0 < a → a < b →
      ∃ (N h : Nat) (u l r : Int),
        History a b N t h (potential a b u l r) ∧ 0 ≤ u ∧ l ≤ u ∧ r ≤ u ∧ h ≤ w) :
    (t-3*w)*(t-3*w) ≤ 8*w*w := by
  apply creditBound
  intro a b ha hab
  obtain ⟨N,h,u,l,r,hist,hu,hl,hr,hits⟩ := runs a b ha hab
  exact ⟨N, h, _, hist, finalPotential a b (Nat.le_of_lt hab) u l r hu hl hr, hits⟩

end ColoringRectangles.Credit

