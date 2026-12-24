module

public import ColoringRectangles.Charge.Definitions
public import ColoringRectangles.Rounds

@[expose] public section

/-!
# The supporting windows in Section 4.4

The cell indices are signed. All divisions in this module are Euclidean
floor divisions. A units-scale source has a slot indexed on its own grid.
-/
namespace ColoringRectangles.Window
open ColoringRectangles.Charge

variable {α : Type} [BEq α] [LawfulBEq α]

theorem nodup (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup _⟩
    simp [List.mem_eraseDups, List.mem_filter]
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem memDedup (x : α) (xs : List α) : x ∈ xs.eraseDups ↔ x ∈ xs :=
  List.mem_eraseDups

variable {t k i : Int} {d b : Bool} {j v : Nat}

/-- Characterization with any integer offset in the trigger window. -/
theorem inBins : k ∈ bins t d j v ↔
    ∃ i : Int, -1 ≤ i ∧ i ≤ 4 ∧ k = (t - dir d * (j+i)) / v := by
  unfold bins
  rw [memDedup, List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨a,?_,?_,he.symm⟩ <;> simp at ha <;> omega
  · rintro ⟨a,h₁,h₂,he⟩
    exact ⟨a,by simp; omega, he.symm⟩

theorem inRem : k ∈ remaining t d j v b ↔
    k ∈ bins t d j v ∧ (b = true → k ∉ bins t d 0 v) := by
  cases b <;> simp [remaining, List.mem_filter, Bool.eq_false_iff,
    List.contains_iff_mem]

theorem nested (x a b : Int) (ha : 0 < a) (hb : 0 < b) :
    x / a / b = x / (a*b) := by
  have iff' : ∀ y : Int, y ≤ x/a/b ↔ y ≤ x/(a*b) := by
    intro y
    rw [Int.le_ediv_iff_mul_le hb, Int.le_ediv_iff_mul_le ha,
      Int.le_ediv_iff_mul_le (Int.mul_pos ha hb), Int.mul_assoc, Int.mul_comm b a]
  exact Int.le_antisymm ((iff' _).mp (Int.le_refl _)) ((iff' _).mpr (Int.le_refl _))

/-- A parent-slot index of every supporting unit is in the target's
window at twice the scale, when the size threshold permits it. -/
theorem parent {r : Nat} (hr : 0 < r) (hj : j ≤ 4)
    (h : k ∈ bins t d j (2*r)) : k ∈ bins (t/2) d 0 r := by
  obtain ⟨a,lo,hi,he⟩ := inBins.mp h
  obtain ⟨p,l,u,hp⟩ := Rounds.coarserWindow t (j+a) (dir d) (by omega)
    (by cases d <;> decide)
  refine inBins.mpr ⟨p,l,u,?_⟩
  simp only [Int.natCast_zero, Int.zero_add, ← hp]
  rw [nested _ _ _ (by decide) (by omega), he]
  simp

/-- If an 8-cell is already seen, the containing larger slot is too. -/
theorem liftEight {r : Nat} (hr : 0 < r)
    (h : k ∈ bins t d j (8*r)) (n : k ∉ bins t d 0 (8*r)) :
    ∃ a, a ∈ remaining t d j 8 true := by
  obtain ⟨i,lo,hi,he⟩ := inBins.mp h
  refine ⟨(t - dir d * (j+i))/8, inRem.mpr ⟨inBins.mpr ⟨i,lo,hi,rfl⟩,?_⟩⟩
  intro _ bad
  obtain ⟨p,l,u,hp⟩ := inBins.mp bad
  apply n
  refine inBins.mpr ⟨p,l,u,?_⟩
  have hh := congrArg (fun x : Int => x / (r:Int)) hp
  change (t - dir d * (j+i))/8/(r:Int) = (t-dir d*((0:Nat)+p))/8/(r:Int) at hh
  rw [nested _ _ _ (by decide) (by omega), nested _ _ _ (by decide) (by omega)] at hh
  rw [he]
  simpa only [Int.natCast_mul, show ((8 : Nat) : Int) = 8 by rfl] using hh

def off (t : Int) (d : Bool) (k : Int) : Nat :=
  (2 + dir d * (t / 4 - k)).toNat

theorem fourOffset (hj : j ≤ 4) (hk : k ∈ remaining t d j 4 b) :
    1 ≤ off t d k ∧ off t d k ≤ 4 := by
  obtain ⟨i,lo,hi,he⟩ := inBins.mp (inRem.mp hk).1
  cases d <;> simp [off,dir] at he ⊢ <;> omega

theorem eightOffset (hj : j ≤ 4) (hk : k ∈ remaining t d j 8 b) :
    t/8 - 1 ≤ k ∧ k ≤ t/8 + 1 := by
  obtain ⟨i,lo,hi,he⟩ := inBins.mp (inRem.mp hk).1
  cases d <;> simp [dir] at he <;> omega

theorem newIndex (hj : j ≤ 4) (hv : v = 4 ∨ v = 8)
    (hk : k ∈ remaining t d j v true) :
    k = (t - dir d * 4) / v - dir d := by
  obtain ⟨hb,hn⟩ := inRem.mp hk
  obtain ⟨i,lo,hi,he⟩ := inBins.mp hb
  have hout : 5 ≤ (j:Int)+i := by
    by_cases h : (j:Int)+i ≤ 4
    · exfalso
      exact hn rfl (inBins.mpr ⟨j+i, by omega, h, by simpa using he⟩)
    · omega
  have neq : k ≠ (t - dir d * 4) / v :=
    fun eq => hn rfl (inBins.mpr ⟨4,by decide,by decide,by simpa using eq⟩)
  rcases hv with rfl|rfl <;> cases d <;> simp [dir] at he neq ⊢ <;> omega

/-- The use of eraseDups here is essential. -/
theorem oneNew (t : Int) (d : Bool) (hj : j ≤ 4) (hv : v = 4 ∨ v = 8) :
    (remaining t d j v true).length ≤ 1 := by
  have nd : (remaining t d j v true).Nodup :=
    List.filter_sublist.nodup (nodup _)
  have h : ∀ k ∈ remaining t d j v true, k = (t - dir d * 4) / v - dir d :=
    fun _ hk => newIndex hj hv hk
  generalize remaining t d j v true = l at nd h ⊢
  cases l with
  | nil => decide
  | cons a l =>
    cases l with
    | nil => simp
    | cons c l =>
      have hn := (List.nodup_cons.mp nd).1
      exact False.elim (hn (List.mem_cons.mpr (.inl ((h a (by simp)).trans
        (h c (by simp)).symm))))
end ColoringRectangles.Window
