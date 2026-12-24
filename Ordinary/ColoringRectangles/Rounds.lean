module

public import Std

@[expose] public section

/-!
Integer inequalities for the dyadic construction. The geometric counts
and realization of the ledger are proved in the companion modules.
This file checks the local witness arithmetic, the rounding of the window,
the one-point estimate, and accumulation over any finite execution.
-/
namespace ColoringRectangles.Rounds

/-- The visited unit cells of an earlier and a later search cannot coincide
if the latter counts the former at the upper end, in addition to all the
rectangles counted before the former's label. -/
theorem witnessStrict (r s earlier later : Nat) (h : r ≤ s)
    (lo : r ≤ earlier) (hi : later < s + 1)
    (lift : r = s → earlier + 1 ≤ later) : r < s := by
  by_cases he : r = s
  · have := lift he
    omega
  · omega

/-- An offset at W transfers to a permitted offset at 2W.
No divisibility assumption is made on the signed cell index. -/
theorem coarserWindow (t m d : Int) (hm : -1 ≤ m ∧ m ≤ 8)
    (hd : d = 1 ∨ d = -1) :
    ∃ k : Int, -1 ≤ k ∧ k ≤ 4 ∧ (t - d*m) / 2 = t/2 - d*k := by
  rcases hd with h|h
  · subst d
    refine ⟨t/2 - (t-m)/2, ?_⟩
    simp only [Int.one_mul]
    omega
  · subst d
    refine ⟨(t+m)/2 - t/2, ?_⟩
    simp only [Int.neg_mul, Int.one_mul]
    omega

/-- Convert the density estimate and disjoint container count into a
contraction at a single point. The constants are C=96 and B=5963/10. -/
theorem contraction (w z m : Nat) (density : z ≤ 96*m)
    (containers : 10*z + 5963*m ≤ 10*w) :
    6923*z ≤ 960*w := by omega

/-- Each entry of the list gives the depth at the start of one round.
A ledger ending at [] references depth zero. -/
inductive Ledger : Nat → Nat → Prop where
  | done : Ledger 0 0
  | more {w v cost rest : Nat}
      (shrink : 6923*v ≤ 960*w)
      (roundCost : cost ≤ 8590*w)
      (tail : Ledger v rest) : Ledger w (cost+rest)

theorem totalColors {w n : Nat} (h : Ledger w n) :
    5963*n ≤ 59468570*w := by
  induction h with
  | done => decide
  | more shrink price tail ih => omega

theorem below9973 {w n : Nat} (pos : 0 < w) (h : Ledger w n) :
    n < 9973*w := by
  have := totalColors h
  omega

end ColoringRectangles.Rounds
