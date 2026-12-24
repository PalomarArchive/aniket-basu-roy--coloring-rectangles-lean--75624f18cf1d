module

public import RectRound.GraphForm

@[expose] public section

/-!
# Executable finite LP queries, certificate checking and phase control

An LP callback is a pure function. Returned rational rates and the proposed
denominator are checked against the actual rows before use. An invalid
response gives none. The control loop is total with n iterations of fuel.
-/
namespace RectRound.LP
open Finset PhaseBits ColoringRectangles.Compression
variable {n : ℕ} {α : Type} [LinearOrder α] {R : Fin n → Rect α}

structure Answer (n : ℕ) where
  D : ℕ
  w : Fin n → ℚ

abbrev Solver (n : ℕ) := Finset (Vertex.Row n) → Answer n

def Answer.OK (F : Finset (Vertex.Row n)) (r : Answer n) : Prop :=
  Vertex.Solves F r.w ∧ 0 < r.D ∧ r.D ≤ 2^(n*n) ∧ ∀ i, Grid r.D (r.w i)

theorem grid_test (D : ℕ) (w : ℚ) :
    Grid D w ↔ ((D*w : ℚ).num.toNat : ℚ) = D*w := by
  constructor
  · rintro ⟨a,h⟩
    rw [← h,Rat.num_natCast,Int.toNat_natCast]
  · exact fun h => ⟨_,h⟩

instance okDec (F : Finset (Vertex.Row n)) (r : Answer n) : Decidable (r.OK F) := by
  unfold Answer.OK Vertex.Solves
  haveI dec (i : Fin n) : Decidable (Grid r.D (r.w i)) :=
    decidable_of_iff _ (grid_test r.D (r.w i)).symm
  infer_instance

def Reliable (R : Fin n → Rect α) (solve : Solver n) :=
  ∀ U : Vertices n, U.Nonempty →
    (solve (Vertex.rows R U)).OK (Vertex.rows R U)

theorem queries_feasible [DenselyOrdered α] (R : Fin n → Rect α) (U : Vertices n) :
    ∃ a : Answer n, a.OK (Vertex.rows R U) := by
  obtain ⟨w,D,h,p,s,gr⟩ := solvable R U
  exact ⟨⟨D,w⟩,(Vertex.rows_iff R U w).mpr h,p,s,gr⟩

/-- A mathematical total oracle exists. This choice is used only in the
existence statement. The driver below takes its solver as an argument. -/
theorem has_reliable [DenselyOrdered α] (R : Fin n → Rect α) : ∃ solve, Reliable R solve := by
  classical
  let f := fun F : Finset (Vertex.Row n) =>
    if h : ∃ a : Answer n, a.OK F then h.choose else ⟨1,fun _ => 0⟩
  refine ⟨f,fun U _ => ?_⟩
  simp only [f,dif_pos (queries_feasible R U)]
  exact (queries_feasible R U).choose_spec

variable {z : Fin n → ℚ}
def candidates (z w : Fin n → ℚ) : Vertices n :=
  univ.filter fun i => 0 < w i ∧ ∀ v, z i / w i * w v ≤ z v

theorem eligible (zn : ∀ i, 0 ≤ z i) (ne : (live z).Nonempty) {w : Fin n → ℚ}
    (h : FiniteRates R (live z) w) : (candidates z w).Nonempty := by
  have f := h.feasible
  obtain ⟨δ,_,fits,b,_,wb,eq⟩ := Phase.until_first zn (fun i => by simp [live]) ne h.nn
    (fun i h => minimal_sub _ _ (f.supp i h)) f.cover
  have e : z b / w b = δ := (div_eq_iff wb.ne').mpr eq.symm
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,wb,by rw [e]; exact fits⟩⟩

abbrev Builder (R : Fin n → Rect α) :=
  ∀ (z : Fin n → ℚ), (∀ i, 0 ≤ z i) → (live z).Nonempty →
    ∀ a : Answer n, a.OK (Vertex.rows R (live z)) → Batch R (n*n) z

variable (build : Builder R) (solve : Solver n)

def loop : ℕ → (z : Fin n → ℚ) → (∀ i, 0 ≤ z i) → Option (List (Output n))
  | 0, z, _ => if (live z).Nonempty then none else some []
  | k+1, z, zn =>
    if ne : (live z).Nonempty then
      let rows := Vertex.rows R (live z)
      let a := solve rows
      if ok : a.OK rows then
        let b := build z zn ne a ok
        (loop k b.step.next (fun i => sub_nonneg.mpr (b.step.served i))).map (b.output :: ·)
      else none
    else some []

private theorem stopped (zn : ∀ i, 0 ≤ z i) (h : ¬(live z).Nonempty) :
    Execution R (n*n) z [] :=
  .done fun i => le_antisymm (le_of_not_gt fun hi => h ⟨i,by simp [live,hi]⟩) (zn i)

theorem sound (k : ℕ) (zn : ∀ i, 0 ≤ z i) {l : List (Output n)}
    (eq : loop build solve k z zn = some l) : Execution R (n*n) z l := by
  induction k generalizing z l with
  | zero =>
    rw [loop] at eq
    split at eq
    · contradiction
    · cases eq; exact stopped zn (by assumption)
  | succ k ih =>
    rw [loop] at eq
    split at eq
    · dsimp only at eq
      split at eq
      · obtain ⟨l',eh,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact .more _ (ih _ eh)
      · contradiction
    · cases eq; exact stopped zn (by assumption)

theorem terminates (good : Reliable R solve) (k : ℕ) (zn : ∀ i, 0 ≤ z i)
    (enough : (live z).card ≤ k) : ∃ l, loop build solve k z zn = some l := by
  induction k generalizing z with
  | zero =>
    have h : ¬(live z).Nonempty := fun ne => (not_le_of_gt (card_pos.mpr ne)) enough
    exact ⟨[],by rw [loop,if_neg h]⟩
  | succ k ih =>
    by_cases ne : (live z).Nonempty
    · have ok := good _ ne
      let b := build z zn ne _ ok
      have lt := card_lt_card b.shrinks
      obtain ⟨l,eq⟩ := ih (z := b.step.next) (fun i => sub_nonneg.mpr (b.step.served i))
        (by omega)
      refine ⟨b.output :: l,?_⟩
      rw [loop,dif_pos ne]
      dsimp only
      rw [dif_pos ok]
      exact congrArg (Option.map (b.output :: ·)) eq
    · exact ⟨[],by rw [loop,dif_neg ne]⟩

end RectRound.LP
