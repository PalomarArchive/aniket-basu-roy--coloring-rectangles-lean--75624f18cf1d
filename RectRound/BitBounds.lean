module

public import RectRound.Section61
public import RectRound.Section62

@[expose] public section

/-!
# Integer representations of the oracle queries

A budget of B bits for a natural number m is written as m < 2^B. A single
positive scale works simultaneously at all vertices. The bounds on the
integer inputs do not assert a running time for an implementation.
-/

namespace RectRound
open Finset

variable {n : ℕ} {J : Type} [Fintype J]

/-- An integer objective with a common positive denominator. -/
def IntegerQuery (u : Fin n → ℝ) (B : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < 2^B ∧ ∃ f : Fin n → ℕ,
    ∀ v, f v < 2^B ∧ (f v : ℝ) = (d : ℝ) * u v

/-- A weighted approximation comparison is preserved in both directions.
The oracle may break ties differently after rescaling. -/
theorem scaled_ratio {u : Fin n → ℝ} {d : ℕ} (hd : 0 < d)
    {f : Fin n → ℕ} (hf : ∀ v, (f v : ℝ) = (d : ℝ) * u v)
    (I A : Vertices n) (ρ : ℝ) :
    mass (fun v => (f v : ℝ)) I ≤ ρ * mass (fun v => (f v : ℝ)) A ↔
      mass u I ≤ ρ * mass u A := by
  have eq (S : Vertices n) : mass (fun v => (f v : ℝ)) S = (d : ℝ) * mass u S := by
    simp only [mass, hf, Finset.mul_sum]
  rw [eq, eq, mul_left_comm ρ, mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hd)]

/-- Natural vertex weight after multiplying by b^n. -/
def integerWeight (C : J → Vertices n) (a b : ℕ) (e : J → ℕ) (v : Fin n) : ℕ :=
  ∑ j, if v ∈ C j then a ^ e j * b ^ (n - e j) else 0

theorem integerWeight_eq (C : J → Vertices n) (a b : ℕ) (hb : 0 < b)
    (e : J → ℕ) (he : ∀ j, e j ≤ n) (v : Fin n) :
    (integerWeight C a b e v : ℝ) =
      (b : ℝ)^n * weight C (fun j => ((a:ℝ) / b)^e j) v := by
  unfold integerWeight weight
  rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hv : v ∈ C j
  · simp only [if_pos hv, Nat.cast_mul, Nat.cast_pow, div_pow]
    have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
    have hpow : (b:ℝ)^n = (b:ℝ)^(n-e j) * (b:ℝ)^e j := by
      rw [← pow_add, Nat.sub_add_cancel (he j)]
    rw [hpow, mul_assoc, mul_div_cancel₀ _ (pow_pos bp (e j)).ne', mul_comm]
  · simp [hv]

theorem integerWeight_le (C : J → Vertices n) (hm : Fintype.card J ≤ n^2)
    (a b : ℕ) (e : J → ℕ) (he : ∀ j, e j ≤ n) (v : Fin n) :
    integerWeight C a b e v ≤ n^2 * (max a b)^n := by
  calc
    integerWeight C a b e v ≤ ∑ _j : J, (max a b)^n := by
      apply sum_le_sum
      intro j _
      split
      · calc
          _ ≤ (max a b)^e j * (max a b)^(n - e j) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
              (Nat.pow_le_pow_left (le_max_right _ _) _)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le (he j)]
      · exact Nat.zero_le _
    _ = Fintype.card J * (max a b)^n := by simp
    _ ≤ n^2 * (max a b)^n := Nat.mul_le_mul_right _ hm

/-- A bound on the base gives a bound on every numerator and the common
denominator. The factor n² contributes at most 2n extra bits. -/
theorem query_bits (C : J → Vertices n) (hm : Fintype.card J ≤ n^2)
    (a b : ℕ) (hb : 0 < b) (e : J → ℕ) (he : ∀ j, e j ≤ n)
    {k : ℕ} (hk : max a b ≤ 2^k) :
    IntegerQuery (weight C (fun j => ((a:ℝ) / b)^e j)) (n*2 + k*n + 1) := by
  have hpow := Nat.pow_le_pow_left hk n
  rw [← pow_mul] at hpow
  refine ⟨b^n, Nat.pow_pos hb, ?_, integerWeight C a b e, fun v => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt ((Nat.pow_le_pow_left (le_max_right a b) n).trans hpow)
      (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega))
  · have hsq := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le 2
    rw [← pow_mul] at hsq
    have h := (integerWeight_le C hm a b e he v).trans (Nat.mul_le_mul hsq hpow)
    rw [← pow_add] at h
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (by omega))
  · rw [Nat.cast_pow]
    exact integerWeight_eq C a b hb e he v

omit [Fintype J] in
private theorem exponent_le (C : J → Vertices n) (U : Vertices n) (j : J) :
    size C U j ≤ n := by
  simpa [size] using card_le_univ (U ∩ C j)

/-- Section 6.1, linear bit bound per integer for a fixed rational base. -/
theorem prices_bits (C : J → Vertices n) (hm : Fintype.card J ≤ n^2)
    (r : ℚ) (hr : 1 < (r:ℝ)) (U : Vertices n) :
    IntegerQuery (weight C (prices C r U)) (n*2 + max r.num.toNat r.den * n + 1) := by
  have hq : 0 ≤ r := by exact_mod_cast (zero_lt_one.trans hr).le
  have hn := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have eq : (r:ℝ) = (r.num.toNat:ℝ) / r.den := by
    rw [Rat.cast_def, ← Int.cast_natCast r.num.toNat, hn]
  unfold prices
  rw [eq]
  exact query_bits C hm _ _ r.den_pos _ (exponent_le C U) Nat.lt_two_pow_self.le

/-- Write q = (201t − 5300)/(201t) without any negative natural subtraction. -/
theorem scale_fraction {t : ℕ} (ht : 53 ≤ t) :
    1 - 1/scale t = ((201*t-5300 : ℕ):ℝ) / ((201*t : ℕ):ℝ) := by
  have hm : 5300 ≤ 201*t := by omega
  have ht0 : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub hm]
  unfold scale
  push_cast
  field_simp
  ring

/-- The explicit trial's base has a common bound on its natural numerator
and denominator, including the exponent-zero step. -/
theorem base_fraction {t n : ℕ} (ht : 53 ≤ t) (ht' : t ≤ 53*n) (i : ℕ) :
    ∃ a b : ℕ, 0 < b ∧ base t i = (a:ℝ) / b ∧
      max a b ≤ 2^30 * (201*53*n)^(53*n) := by
  let s := t - i - 1
  let b := (201*t)^s
  let p := (201*t-5300)^s
  let a := b + 1073741823 * p
  have hb : 0 < b := Nat.pow_pos (by omega)
  have hp : p ≤ b := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hn : b ≤ (201*53*n)^(53*n) := by
    apply (Nat.pow_le_pow_left (show 201*t ≤ 201*53*n by omega) s).trans
    exact Nat.pow_le_pow_right (by omega) (by unfold s; omega)
  refine ⟨a, b, hb, ?_, ?_⟩
  · have hb' : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    have hβ : beta = (1073741823:ℝ) := by norm_num [beta]
    unfold base horizon
    rw [scale_fraction ht, hβ, div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
    change 1 + 1073741823 * ((p:ℝ)/b) = ((b + 1073741823*p : ℕ):ℝ)/b
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, div_self hb', mul_div_assoc]
  · apply le_trans _ (Nat.mul_le_mul_left (2^30) hn)
    unfold a
    norm_num
    omega

/-- Section 6.2, a uniform cubic bit bound per integer over the entire
range of trial lengths, all steps and all residual families. -/
theorem tariff_bits (C : J → Vertices n) (hm : Fintype.card J ≤ n^2)
    {t : ℕ} (ht : 53 ≤ t) (ht' : t ≤ 53*n) (i : ℕ) (U : Vertices n) :
    IntegerQuery (weight C (tariff C t i U))
      (n*2 + (30 + (14+n)*(53*n))*n + 1) := by
  obtain ⟨a, b, hb, e, hM⟩ := base_fraction ht ht' i
  have hpow : max a b ≤ 2^(30 + (14+n)*(53*n)) := by
    rw [pow_add, pow_mul, pow_add]
    exact hM.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul (by decide : (201*53:ℕ) ≤ 2^14) Nat.lt_two_pow_self.le) _))
  unfold tariff
  rw [e]
  exact query_bits C hm _ _ hb _ (fun j => (Nat.sub_le _ _).trans (exponent_le C U j)) hpow

end RectRound
