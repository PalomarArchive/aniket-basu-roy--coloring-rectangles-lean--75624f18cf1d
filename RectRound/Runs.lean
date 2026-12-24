module

public import RectRound.Fraction

@[expose] public section

/-!
# Extracting color classes and trying every prefix (Sections 6.1 and 6.2)

A run uses the original point-clique incidence table throughout. Its sets
are empty after at most n extractions. We can therefore bound the best
of n+1 completions using a prefix of any natural length, including one
specified via a real-valued upper bound unavailable to the algorithm.
-/

open Finset
noncomputable section
namespace RectRound
variable {n : ℕ} {J : Type}

/-- A palette of size k on U. Color values outside U are immaterial. -/
def Colors (C : J → Vertices n) (U : Vertices n) (k : ℕ) :=
  ∃ c : Fin n → ℕ, (∀ v ∈ U, c v < k) ∧
    ∀ j, ∀ v ∈ U ∩ C j, ∀ u ∈ U ∩ C j, c v = c u → v = u

/-- The interface to the ordinary coloring theorem on residual sets. -/
def Finish (C : J → Vertices n) [Fintype J] :=
  ∀ U, Colors C U (9973 * depth C U)

structure Run (C : J → Vertices n) where
  U : ℕ → Vertices n
  A : ℕ → Vertices n
  start : U 0 = univ
  step : ∀ i, U (i+1) = U i \ A i
  sub : ∀ i, A i ⊆ U i
  ind : ∀ i, Indep C (A i)
  progress : ∀ i, (U i).Nonempty → (A i).Nonempty

variable {C : J → Vertices n}

/-- Restoring one deleted independent set costs one fresh color. -/
theorem Colors.restore {U A : Vertices n} {k : ℕ} (h : Colors C (U \ A) k)
    (ha : Indep C A) : Colors C U (k+1) := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨fun v => if v ∈ A then k else c v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simp only [if_pos hvA]
      exact Nat.lt_succ_self k
    simp only [if_neg hvA]
    exact Nat.lt_succ_of_lt (hc v (mem_sdiff.mpr ⟨hv, hvA⟩))
  · intro j v hv u hu eq
    obtain ⟨hvU, hvC⟩ := mem_inter.mp hv
    obtain ⟨huU, huC⟩ := mem_inter.mp hu
    by_cases hvA : v ∈ A
    · by_cases huA : u ∈ A
      · exact card_le_one.mp (ha j) v (mem_inter.mpr ⟨hvA, hvC⟩) u
          (mem_inter.mpr ⟨huA, huC⟩)
      · simp only [if_pos hvA, if_neg huA] at eq
        exact ((hc u (mem_sdiff.mpr ⟨huU, huA⟩)).ne eq.symm).elim
    · by_cases huA : u ∈ A
      · simp only [if_neg hvA, if_pos huA] at eq
        exact ((hc v (mem_sdiff.mpr ⟨hvU, hvA⟩)).ne eq).elim
      · simp only [if_neg hvA, if_neg huA] at eq
        exact he j v (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvU, hvA⟩, hvC⟩)
          u (mem_inter.mpr ⟨mem_sdiff.mpr ⟨huU, huA⟩, huC⟩) eq

namespace Run

def residual (A : ℕ → Vertices n → Vertices n) : ℕ → Vertices n
  | 0 => univ
  | i+1 => let U := residual A i; U \ A i U

/-- Iterate a class selector that may depend on the current step. -/
def make (A : ℕ → Vertices n → Vertices n)
    (h : ∀ i U, A i U ⊆ U ∧ Indep C (A i U) ∧ (U.Nonempty → (A i U).Nonempty)) :
    Run C where
  U := residual A
  A i := A i (residual A i)
  start := rfl
  step _ := rfl
  sub i := (h i _).1
  ind i := (h i _).2.1
  progress i := (h i _).2.2

theorem make_eq (A : ℕ → Vertices n → Vertices n)
    (h : ∀ i U, A i U ⊆ U ∧ Indep C (A i U) ∧ (U.Nonempty → (A i U).Nonempty))
    (i : ℕ) : (make A h).A i = A i ((make A h).U i) := rfl

variable (b : Run C)

theorem size_step (i : ℕ) (j : J) :
    size C (b.U (i+1)) j + size C (b.A i) j = size C (b.U i) j := by
  have e : b.U (i+1) ∩ C j = (b.U i ∩ C j) \ (b.A i ∩ C j) := by
    rw [b.step]
    ext v
    simp only [mem_sdiff, mem_inter]
    tauto
  unfold size
  rw [e]
  exact card_sdiff_add_card_eq_card (inter_subset_inter_right (b.sub i))

theorem hits (i : ℕ) (j : J) :
    size C (b.U (i+1)) j ≤ size C (b.U i) j ∧
    size C (b.U i) j ≤ size C (b.U (i+1)) j + 1 := by
  rw [← b.size_step i j]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (b.ind i j) _⟩

theorem drop (i : ℕ) (j : J) :
    (size C (b.U i) j : ℝ) - (size C (b.U (i+1)) j : ℝ) = (size C (b.A i) j : ℝ) := by
  rw [← b.size_step i j, Nat.cast_add, add_sub_cancel_left]

theorem remaining (i : ℕ) : (b.U i).card ≤ n - i := by
  induction i with
  | zero => simp [b.start]
  | succ i ih =>
    have e := card_sdiff_add_card_eq_card (b.sub i)
    rw [b.step i]
    by_cases h : 0 < (b.U i).card
    · have ha := card_pos.mpr (b.progress i (card_pos.mp h))
      omega
    · omega

theorem done : b.U n = ∅ := by
  apply card_eq_zero.mp
  have h := b.remaining n
  omega

/-- Reinsert all the extracted classes. -/
theorem prepend (i : ℕ) {k : ℕ} (h : Colors C (b.U i) k) :
    Colors C univ (i+k) := by
  induction i generalizing k with
  | zero => simpa [b.start] using h
  | succ i ih =>
    rw [b.step i] at h
    rw [Nat.succ_add, ← Nat.add_succ]
    exact ih (h.restore (b.ind i))

variable [Fintype J]

theorem finish (hf : Finish C) (i : ℕ) :
    Colors C univ (i+9973*depth C (b.U i)) :=
  b.prepend i (hf _)

def best : ℕ :=
  (range (n+1)).inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun i => i + 9973 * depth C (b.U i))

theorem best_colors (hf : Finish C) : Colors C univ b.best := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := range (n+1))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero n)) (fun i => i + 9973 * depth C (b.U i))
  unfold best
  rw [hi]
  exact b.finish hf i

theorem best_le (i : ℕ) : b.best ≤ i + 9973 * depth C (b.U i) := by
  have h (a : ℕ) (ha : a ≤ n) : b.best ≤ a + 9973 * depth C (b.U a) :=
    inf'_le (fun i => i + 9973 * depth C (b.U i)) (mem_range.mpr (Nat.lt_succ_of_le ha))
  by_cases hi : i ≤ n
  · exact h i hi
  have h0 : depth C ∅ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j _
    simp [size]
  have hend := h n le_rfl
  rw [b.done, h0] at hend
  omega

end Run
end RectRound
