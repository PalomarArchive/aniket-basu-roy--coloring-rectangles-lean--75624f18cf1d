module

public import RectRound.PhaseBlocks
public import RectRound.Fraction

@[expose] public section

/-!
# Clearing the denominators of a schedule

The integer lengths count new labels in each phase. A phase load counts
the copies of one vertex. Only the sum of loads over time is bounded by one.
No rationality of coordinates is needed.
-/
namespace RectRound.Slice
open Finset
variable {p n : ℕ} {α : Type} [LinearOrder α]

private theorem clearDen (q : ℚ) (hq : 0 ≤ q) (M : ℕ) (hd : q.den ∣ M) :
    ∃ a : ℕ, (a : ℚ) = q * M := by
  obtain ⟨t,rfl⟩ := hd
  refine ⟨q.num.toNat * t, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
    ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]

/-- At a fixed slice, assign ordinal labels from a fractional schedule.
The multiplication identity converts the number of labels to the duration. -/
theorem rational_assign (key : Fin n → α) (N : Fin n → Finset (Fin n))
    (move : ∀ p u v q, p ∈ N q → u ∈ N v → key u ≤ key p → key q ≤ key v → u ∈ N q)
    (Δ : Fin p → ℚ) (load : Fin p → Fin n → ℚ)
    (hd : ∀ i, 0 < Δ i) (hn : ∀ i v, 0 ≤ load i v) (ht : ∀ v, ∑ i, load i v ≤ 1)
    (last : Fin p) (hl : ∀ i, i ≤ last) (v₀ : Fin n) (h₀ : 0 < load last v₀)
    (P : Fin n → Prop) (hv₀ : P v₀)
    (cover : ∀ i j, i ≤ j → ∀ v, 0 < load j v → P v → Δ i ≤ ∑ u ∈ N v, load i u) :
    ∃ M m : ℕ, 0 < M ∧ (m : ℝ) = ((∑ i, Δ i : ℚ) : ℝ) * M ∧
    ∃ L : Fin n → Finset ℕ, (∀ v, (L v).card ≤ M) ∧
      (∀ k < m, ∃ u ∈ N v₀, k ∈ L u) ∧
      (∀ v, P v → ∀ k ∈ L v, ∀ t < k, ∃ u ∈ N v, t ∈ L u) := by
  let M := (∏ i, (Δ i).den) * (∏ i, ∏ v, (load i v).den)
  have hM : 0 < M := mul_pos (prod_pos fun _ _ => Rat.den_pos _)
    (prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _)
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have hdM (i : Fin p) : (Δ i).den ∣ M :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => (Δ j).den) (mem_univ i)) _
  have hwM (i : Fin p) (v : Fin n) : (load i v).den ∣ M := by
    apply dvd_mul_of_dvd_right
    exact (dvd_prod_of_mem (fun u => (load i u).den) (mem_univ v)).trans
      (dvd_prod_of_mem (fun j => ∏ u, (load j u).den) (mem_univ i))
  choose a ha using fun i => clearDen (Δ i) (hd i).le M (hdM i)
  choose w hw using fun i v => clearDen (load i v) (hn i v) M (hwM i v)
  have wpos (i : Fin p) (v : Fin n) : 0 < w i v ↔ 0 < load i v := by
    rw [← Nat.cast_pos (α := ℚ), hw, mul_pos_iff_of_pos_right hMq]
  have wh (v : Fin n) : ∑ i, w i v ≤ M := by
    rw [← Nat.cast_le (α := ℚ), Nat.cast_sum]
    simp only [hw, ← sum_mul]
    exact (mul_le_mul_of_nonneg_right (ht v) hMq.le).trans_eq (one_mul _)
  have wc (i j : Fin p) (hij : i ≤ j) (v : Fin n) (hv : 0 < w j v) (hp : P v) :
      a i ≤ ∑ u ∈ N v, w i u := by
    rw [← Nat.cast_le (α := ℚ), ha, Nat.cast_sum]
    simp only [hw, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (cover i j hij v ((wpos j v).mp hv) hp) hMq.le
  refine ⟨M, ∑ i, a i, hM, ?_, assign key N move a w M wh last hl v₀
    ((wpos _ _).mpr h₀) P hv₀ wc⟩
  have hh : ((∑ i, a i : ℕ) : ℚ) = (∑ i, Δ i) * M := by
    simp only [Nat.cast_sum, ha, sum_mul]
  simpa only [Rat.cast_natCast, Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) hh

end RectRound.Slice
