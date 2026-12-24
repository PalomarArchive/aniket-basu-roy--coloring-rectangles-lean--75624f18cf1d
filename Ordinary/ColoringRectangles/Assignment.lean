module

public import ColoringRectangles.Execution

@[expose] public section

/-!
# Descending simultaneous assignment

Represent a still waiting rectangle by its provisional base placement.
At width W only placements of width < W can be changed. Every source in
a test at W or above has width at least 4W, so simultaneous updates
preserve every test result already used, including those at W.
-/
namespace ColoringRectangles.Assignment
open Geometry WitnessBridge Execution Totals Charge
open Classical
noncomputable section
variable {α : Type} {F : Family α} {P : α → Placed} {h : Nat}

def initial (F : Family α) (i : α) : Placed :=
  ⟨F.R i, F.r i, cell F i (F.r i), true, true, F.y i, fun _ => rfl⟩

def raised (F : Family α) (i : α) (h : Nat) (d : Bool) : Placed :=
  ⟨F.R i, 2^h, cell F i (2^h), d, false, F.y i, by simp⟩

def fires (F : Family α) (P : α → Placed) (i : α) (h : Nat) (d : Bool) :=
  theta d * 2^h ≤ load F P i d (2^h)

/-- Initial equality with W takes precedence. In a tie between signs
the vertical direction (true) wins. -/
def step (F : Family α) (P : α → Placed) (h : Nat) (i : α) : Placed :=
  if (P i).size < 2^h then
    if fires F P i h true then raised F i h true
    else if fires F P i h false then raised F i h false
    else P i
  else P i

theorem stepCases (F : Family α) (P : α → Placed) (h : Nat) (i : α) :
    step F P h i = P i ∨
    ((P i).size < 2^h ∧ ∃ d, fires F P i h d ∧ step F P h i = raised F i h d) := by
  unfold step
  split
  · rename_i lt
    split
    · rename_i f
      exact Or.inr ⟨lt,true,f,rfl⟩
    · split
      · rename_i f
        exact Or.inr ⟨lt,false,f,rfl⟩
      · exact Or.inl rfl
  · exact Or.inl rfl

theorem grows (F : Family α) (P : α → Placed) (h : Nat) (i : α) :
    (P i).size ≤ (step F P h i).size := by
  rcases stepCases F P h i with e|⟨lt,d,_,e⟩
  · rw [e]; exact Nat.le_refl _
  · rw [e]; exact Nat.le_of_lt lt

theorem noHit {t : α} {d e : Bool} {s : Placed} {W : Nat} (pos : 0 < W)
    (small : s.size ≤ W) : ¬ hit F t d W s e := by
  rintro ⟨_,r,eq,large,_⟩
  have low := Nat.mul_le_mul_right W (show 4 ≤ r by omega)
  omega

/-- A hit is unchanged under this step at every test width at least W. -/
theorem hitStable (F : Family α) (P : α → Placed) (i t : α) (d e : Bool)
    {W : Nat} (high : 2^h ≤ W) :
    hit F t d W (step F P h i) e ↔ hit F t d W (P i) e := by
  rcases stepCases F P h i with eq|⟨lt,sign,_,eq⟩
  · rw [eq]
  · rw [eq]
    have pos : 0 < W := by omega
    exact iff_of_false (noHit pos high) (noHit pos (by omega))

theorem loadStable (F : Family α) (P : α → Placed) (t : α) (d : Bool)
    {W : Nat} (high : 2^h ≤ W) :
    load F (step F P h) t d W = load F P t d W := by
  unfold load
  congr 1
  funext i
  rw [hitStable F P i t d false high,hitStable F P i t d true high]


/-- At and above k, every choice has been made and the responses of all
promoted targets have their final supporting loads. -/
structure Stage (F : Family α) (P : α → Placed) (k : Nat) : Prop where
  aligns : Alignment F P
  promote : ∀ t ∈ F.L, (P t).base = false →
    2^k ≤ (P t).size ∧ theta (P t).sign * (P t).size ≤ load F P t (P t).sign (P t).size
  survive : ∀ t ∈ F.L, ∀ d, ∀ j ≤ F.n, k ≤ j → (P t).size < 2^j →
    load F P t d (2^j) < theta d * 2^j

theorem start (F : Family α) : Stage F (initial F) (F.n+1) := by
  refine ⟨⟨fun _ _ => rfl, F.init.scale, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Nat.le_refl _, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,?_,?_⟩
  · intro i _ hb
    contradiction
  · intro i _ d j le ge
    omega

theorem alignedStep (a : Alignment F P) (le : h ≤ F.n) : Alignment F (step F P h) := by
  constructor
  · intro i hi
    rcases stepCases F P h i with e|⟨_,_,_,e⟩
    · rw [e]; exact a.rect i hi
    · rw [e]; rfl
  · intro i hi
    rcases stepCases F P h i with e|⟨_,_,_,e⟩
    · rw [e]; exact a.size i hi
    · rw [e]; exact ⟨h,le,rfl⟩
  · intro i hi
    rcases stepCases F P h i with e|⟨_,_,_,e⟩
    · rw [e]; exact a.cell i hi
    · rw [e]; rfl
  · intro i hi
    rcases stepCases F P h i with e|⟨_,_,_,e⟩
    · rw [e]; exact a.mark i hi
    · rw [e]; rfl
  · intro i hi
    exact Nat.le_trans (a.init i hi) (grows F P h i)
  · intro i hi
    rcases stepCases F P h i with e|⟨lt,d,_,e⟩
    · rw [e]; exact a.base i hi
    · rw [e]
      have lt' := Nat.lt_of_le_of_lt (a.init i hi) lt
      exact iff_of_false (by simp [raised]) (Nat.ne_of_lt lt')

theorem declined (F : Family α) (P : α → Placed) (i : α)
    (lt : (step F P h i).size < 2^h) (d : Bool) :
    load F P i d (2^h) < theta d * 2^h := by
  have old := Nat.lt_of_le_of_lt (grows F P h i) lt
  rw [step, if_pos old] at lt
  split at lt
  · exact False.elim (Nat.lt_irrefl _ lt)
  · rename_i noPos
    split at lt
    · exact False.elim (Nat.lt_irrefl _ lt)
    · rename_i noNeg
      cases d
      · exact Nat.lt_of_not_ge noNeg
      · exact Nat.lt_of_not_ge noPos


theorem advance (s : Stage F P (h+1)) (le : h ≤ F.n) : Stage F (step F P h) h := by
  refine ⟨alignedStep s.aligns le,?_,?_⟩
  · intro t ht hb
    rcases stepCases F P h t with e|⟨lt,d,fire,e⟩
    · rw [e] at hb ⊢
      obtain ⟨high,trigger⟩ := s.promote t ht hb
      have ge := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_succ h)) high
      rw [loadStable F P t _ ge]
      exact ⟨ge,trigger⟩
    · rw [e]
      change 2^h ≤ 2^h ∧ theta d * 2^h ≤ load F (step F P h) t d (2^h)
      rw [loadStable F P t d (Nat.le_refl _)]
      exact ⟨Nat.le_refl _,fire⟩
  · intro t ht d j up hj small
    rw [loadStable F P t d (Nat.pow_le_pow_right (by decide) hj)]
    by_cases eq : h = j
    · subst j
      exact declined F P t small d
    · exact s.survive t ht d j up (by omega)
        (Nat.lt_of_le_of_lt (grows F P h t) small)

/-- Deterministic descending sweep, counting from the largest scale.
Taking n+1 steps includes the final width 1. -/
def sweep (F : Family α) : Nat → α → Placed
  | 0 => initial F
  | m+1 => step F (sweep F m) (F.n - m)

theorem progress (F : Family α) {m : Nat} (le : m ≤ F.n+1) :
    Stage F (sweep F m) (F.n+1-m) := by
  induction m with
  | zero => exact start F
  | succ m ih =>
    have prev := ih (by omega)
    rw [show F.n+1-m = F.n-m+1 by omega] at prev
    rw [sweep,show F.n+1-(m+1) = F.n-m by omega]
    exact advance prev (by omega)

def placement (F : Family α) : α → Placed := sweep F (F.n+1)

theorem complete (F : Family α) : Stage F (placement F) 0 := by
  have hs := progress F (Nat.le_refl (F.n+1))
  rw [Nat.sub_self] at hs
  exact hs

theorem aligned (F : Family α) : Alignment F (placement F) :=
  (complete F).aligns

theorem decisions (F : Family α) : Decisions F (placement F) :=
  ⟨fun t ht hb => ((complete F).promote t ht hb).2,
    fun t ht d h le lt => (complete F).survive t ht d h le (Nat.zero_le _) lt⟩


theorem schedule (F : Family α) (rank : ∀ i ∈ F.L, ∀ t ∈ F.L, i ≠ t →
    RankedPair (F.R i) (F.R t)) (t : α) (ht : t ∈ F.L) : Schedule F (placement F) t :=
  Execution.schedule (aligned F) (decisions F) ht (fun i hi => rank i hi t ht)

theorem existsSchedule (F : Family α) (rank : ∀ i ∈ F.L, ∀ t ∈ F.L, i ≠ t →
    RankedPair (F.R i) (F.R t)) :
    ∃ P, Alignment F P ∧ ∀ t ∈ F.L, Schedule F P t :=
  ⟨placement F, aligned F, schedule F rank⟩

end
end ColoringRectangles.Assignment
