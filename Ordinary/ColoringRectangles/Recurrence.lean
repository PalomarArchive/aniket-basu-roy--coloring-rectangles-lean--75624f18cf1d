module

public import ColoringRectangles.Promotion

@[expose] public section

/-!
# Bounding promotions by the exact rational recurrence

A Tree records local windows of size W with their actual lists of
intermediate rectangles and potential supporting sources. The children
are fixed by the parent's proper matching sources at 4W. No field of a
Tree assumes a bound on the number of promotions or a beta inequality.
-/
namespace ColoringRectangles.Promotion
open Layer Geometry Charge Window Totals
noncomputable section
variable {W j : Nat} {T : Rect} {t : Int} {d b : Bool} {rs : List Rect} {U : List Source}

structure Local (T : Rect) (t : Int) (d : Bool) (W j : Nat) (b : Bool)
    (rs : List Rect) (U : List Source) : Prop where
  scale : 0 < W
  offset : j ≤ 4
  valid : ∀ s ∈ U, s.valid d T
  cross : ∀ R ∈ rs, Cross d R T
  fibers : FiberCap rs d W j
  trigger : ∀ R ∈ rs, theta d * W ≤ count (tokens U) (test R t d j)
  survived : b = true → count (tokens U) (test T t d 0) ≤ theta d * W
  earlier : count (tokens U) (coarse T t d) ≤ 2 * (theta d * W)
  four : ∀ k ∈ remaining t d j 4 b, ∀ e,
    count U (diagonal T .four (slice k) e) ≤ 16*(4*W)
  eight : EightDepth T t d W U (remaining t d j 8 b)

inductive Tree (T : Rect) (d : Bool) : Int → Nat → Nat → Bool → List Rect → Prop
  | empty {t : Int} {W j : Nat} {b : Bool} : Tree T d t W j b []
  | node {t : Int} {W j : Nat} {b : Bool} {rs : List Rect} {U : List Source} (here : Local T t d W j b rs U)
      (next : ∀ k ∈ remaining t d j 4 b,
        Tree T d (t/4) (4*W) (off t d k) true (children T d U k)) :
      Tree T d t W j b rs

def score (l : Nat) (t : Int) (d : Bool) (k : Int) :=
  32 * den d l + 2 * g d (off t d k) * betaNum l (t/4) d (off t d k) true

theorem den_succ (d : Bool) (l : Nat) : den d (l+1) = den d l * theta d := by
  simp only [den,Nat.pow_succ, Nat.mul_assoc]

theorem beta_succ (l : Nat) (t : Int) (d : Bool) (j : Nat) (b : Bool) :
    betaNum (l+1) t d j b =
      initial b (remaining t d j 8 b) * den d (l+1) +
      8 * otherCost t d (remaining t d j 8 b) * den d l +
      4 * total (remaining t d j 4 b) (score l t d) := by
  rw [betaNum]; rfl

theorem oneEight (hj : j ≤ 4) (t : Int) (d : Bool) :
    otherCost t d (remaining t d j 8 true) ≤ if d then 112 else 64 := by
  have hlen := oneNew t d hj (v:=8) (.inr rfl)
  have ho : ∀ k ∈ remaining t d j 8 true, t/8-1 ≤ k ∧ k ≤ t/8+1 :=
    fun _ h => eightOffset hj h
  generalize remaining t d j 8 true = xs at hlen ho ⊢
  cases xs with
  | nil =>
    cases d <;> change 0 ≤ _ <;> exact Nat.zero_le _
  | cons k ks =>
    have hk := ho k (by simp)
    have he : ks = [] := by simpa using hlen
    subst ks
    have small : depth ([(k-2,1)]) = 32 := by
      simp [depth,toCell,List.eraseDups_cons,strictlyInside]
    cases d <;> simp [otherCost,small] <;> omega

theorem oneFour (hj : j ≤ 4) (t : Int) (d : Bool) :
    total (remaining t d j 4 true) (score 0 t d) ≤
      32 * den d 0 + (if d then 20 else 32) * betaNum 0 0 d 0 true := by
  have hlen := oneNew t d hj (v:=4) (.inl rfl)
  have ho : ∀ k ∈ remaining t d j 4 true, off t d k ≤ 4 :=
    fun _ h => (fourOffset hj h).2
  generalize remaining t d j 4 true = xs at hlen ho ⊢
  cases xs with
  | nil => exact Nat.zero_le _
  | cons k ks =>
    have hk := ho k (by simp)
    have he : ks = [] := by simpa using hlen
    subst ks
    cases d <;> simp [score,g,betaNum,theta] at * <;> omega

theorem stationary (hj : j ≤ 4) (t : Int) (d : Bool) :
    betaNum 1 t d j true ≤ theta d * betaNum 0 t d j true := by
  have he := oneEight hj t d
  have hf := oneFour hj t d
  have hi : initial true (remaining t d j 8 true) ≤ 3 := by
    unfold initial
    simp only [if_true]
    split <;> decide
  rw [beta_succ 0]
  cases d <;> simp only [den,theta,if_true,Bool.false_eq_true,if_false,
    Nat.pow_one, Nat.pow_zero, Nat.mul_one,betaNum] at he hf ⊢ <;> omega

def Estimate (l : Nat) (t : Int) (d : Bool) (W j : Nat) (b : Bool) (rs : List Rect) :=
  den d l * rs.length ≤ g d j * betaNum l t d j b * W

theorem advance (h : Local T t d W j b rs U) (l : Nat)
    (prev : ∀ k ∈ remaining t d j 4 b, Estimate l (t/4) d (4*W) (off t d k)
      true (children T d U k)) :
    Estimate (l+1) t d W j b rs := by
  let F := remaining t d j 4 b
  let E := remaining t d j 8 b
  let m := count (tokens U) (test T t d j)
  have fourSum : den d l * total F (fun k => count (tokens U) (part T d .four (slice k))) ≤
      4 * total F (score l t d) * W := by
    rw [← total_mul, Nat.mul_comm (4 * total F _) W, Nat.mul_comm 4 (total F _),
        ← Nat.mul_assoc, Nat.mul_comm (W * total F _) 4, ← Nat.mul_assoc, ← total_mul]
    apply total_mono
    intro k hk
    have hc := Nat.mul_le_mul_left (den d l) (fourBound k h.valid (h.four k hk))
    refine Nat.le_trans hc ?_
    rw [Nat.mul_add,show den d l * (2*(children T d U k).length) =
        2 * (den d l * (children T d U k).length) by ac_rfl]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (prev k hk)) _) ?_
    unfold score
    rw [Nat.mul_add]
    exact Nat.le_of_eq (by congr 1 <;> ac_rfl)
  have eight := eightBound h.eight h.valid (fun _ hk => eightOffset h.offset hk)
  have partBound := partition h.offset h.survived h.earlier
  have hm : den d l * m ≤ betaNum (l+1) t d j b * W := by
    rw [beta_succ,den_succ,Nat.add_mul,Nat.add_mul]
    refine Nat.le_trans (Nat.mul_le_mul_left (den d l) partBound) ?_
    unfold remainderCost
    rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc]
    refine Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) ?_) fourSum
    exact Nat.le_trans (Nat.mul_le_mul_left (den d l) eight) (Nat.le_of_eq (by ac_rfl))
  have hcount := doubleCount h.scale h.cross h.fibers h.trigger
  unfold Estimate
  rw [den_succ,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left (den d l) hcount) ?_
  rw [← Nat.mul_assoc, Nat.mul_comm (den d l) (g d j), Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hm

/-- The recurrence holds at every refinement level. At level zero we
use only surviving targets and descend through proper matching children. -/
theorem promote (tree : Tree T d t W j b rs) :
    ∀ l : Nat, (l = 0 → b = true) → Estimate l t d W j b rs := by
  induction tree with
  | empty => intro l _; simp [Estimate]
  | @node t W j b rs U h next ih =>
    intro l hb
    cases l with
    | succ n => exact advance h n (fun k hk => ih k hk n (fun _ => rfl))
    | zero =>
      have hb' := hb rfl
      subst b
      have step := advance h 0 (fun k hk => ih k hk 0 (fun _ => rfl))
      unfold Estimate at step ⊢
      rw [den_succ] at step
      apply Nat.le_of_mul_le_mul_left _ (show 0 < theta d by cases d <;> decide)
      have htop := Nat.mul_le_mul_right W
        (Nat.mul_le_mul_left (g d j) (stationary h.offset t d))
      rw [← Nat.mul_assoc, Nat.mul_comm (theta d) (den d 0)]
      exact Nat.le_trans step (Nat.le_trans htop (Nat.le_of_eq (by ac_rfl)))

theorem twoRefinements (tree : Tree T d t W j b rs) :
    den d 2 * rs.length ≤ g d j * betaNum 2 t d j b * W :=
  promote tree 2 (by simp)

end
end ColoringRectangles.Promotion
