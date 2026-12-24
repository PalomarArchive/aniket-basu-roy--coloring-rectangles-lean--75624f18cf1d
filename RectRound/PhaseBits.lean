module

public import RectRound.Fraction

@[expose] public section

/-!
# Rational encoding of the phases

A rate vector comes with a common denominator D ≤ 2^B, and the unscaled
greedy weights are multiples of 1/D. We permit arbitrary such vectors and
lists of weights, without assumptions on how a linear program was solved.
The only stopping rule needed here is a positive-rate completion and no
oversupply. Durations are retained alongside the output weights.
-/

namespace RectRound.PhaseBits
open Finset

/-- A nonnegative multiple of 1/Q, for Q positive. -/
def Grid (Q : ℕ) (u : ℚ) : Prop := ∃ a : ℕ, (a : ℚ) = Q * u

variable {D Q K n B k : ℕ} {u v : ℚ}

theorem Grid.one (Q : ℕ) : Grid Q 1 := ⟨Q, (mul_one _).symm⟩

theorem Grid.nonneg (hu : Grid Q u) (hp : 0 < Q) : 0 ≤ u := by
  obtain ⟨a,ha⟩ := hu
  exact nonneg_of_mul_nonneg_right (ha ▸ Nat.cast_nonneg a) (Nat.cast_pos.mpr hp)

theorem Grid.refine (hu : Grid Q u) (K : ℕ) : Grid (Q*K) u := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨a*K, by rw [Nat.cast_mul,Nat.cast_mul,ha]; ring⟩

theorem Grid.add (hu : Grid Q u) (hv : Grid Q v) : Grid Q (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a+b, by rw [Nat.cast_add,ha,hb,mul_add]⟩

theorem Grid.sub (hu : Grid Q u) (hv : Grid Q v) (h : v ≤ u) : Grid Q (u-v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have le : b ≤ a := by
    rw [← Nat.cast_le (α := ℚ),ha,hb]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q)
  exact ⟨a-b, by rw [Nat.cast_sub le,ha,hb,mul_sub]⟩

/-- For one greedy split, C contains the whole atoms, e is taken from
atom t, and q is the required rate. Both parts stay on the same grid. -/
theorem split_grid {ι : Type} (a : ι → ℚ) (C : Finset ι) (t : ι) {q e : ℚ}
    (ha : ∀ i, Grid D (a i)) (hq : Grid D q) (hn : 0 ≤ e) (ht : e ≤ a t)
    (he : e + ∑ i ∈ C, a i = q) : Grid D e ∧ Grid D (a t - e) := by
  have whole : Grid D (∑ i ∈ C, a i) :=
    sum_induction a (Grid D) (fun _ _ => Grid.add) ⟨0, by simp⟩ (fun i _ => ha i)
  have part := hq.sub whole (by linarith)
  rw [show q - ∑ i ∈ C, a i = e by linarith] at part
  exact ⟨part,(ha t).sub part ht⟩

/-- One step with old residual demands r. The bottleneck b need not be
unique. The list of atoms may have repetitions and zero entries. -/
structure Step (B : ℕ) (r : Fin n → ℚ) where
  D : ℕ
  pos : 0 < D
  small : D ≤ 2^B
  x : Fin n → ℚ
  rate : ∀ i, Grid D (x i)
  unit : ∀ i, x i ≤ 1
  atom : List ℚ
  count : atom.length ≤ n + 1
  weights : ∀ a ∈ atom, Grid D a ∧ a ≤ 8
  δ : ℚ
  duration : 0 < δ
  served : ∀ i, δ * x i ≤ r i
  b : Fin n
  positive : 0 < x b
  finish : δ * x b = r b

variable {r : Fin n → ℚ} {out : List ℚ}

def Step.next (p : Step B r) (i : Fin n) : ℚ := r i - p.δ * p.x i

def Step.record (p : Step B r) : List ℚ := p.δ :: p.atom.map (p.δ * ·)

/-- The new denominator is Q times K = D x_b, for residuals, duration,
and all scaled atom weights simultaneously. -/
theorem phase_den (p : Step B r) (hr : ∀ i, Grid Q (r i) ∧ r i ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ K ≤ p.D ∧ (K : ℚ) = p.D * p.x p.b ∧
      (∀ i, Grid (Q*K) (p.next i) ∧ p.next i ≤ 1) ∧
      ∀ y ∈ p.record, Grid (Q*K) y ∧ y ≤ ((2^B*8 : ℕ) : ℚ) := by
  obtain ⟨K,hk⟩ := p.rate p.b
  have dp : 0 < (p.D : ℚ) := Nat.cast_pos.mpr p.pos
  have kp : 0 < K := Nat.cast_pos (α := ℚ) |>.mp (by rw [hk]; exact mul_pos dp p.positive)
  have kle : K ≤ p.D := by
    rw [← Nat.cast_le (α := ℚ),hk]
    exact (mul_le_mul_of_nonneg_left (p.unit p.b) dp.le).trans_eq (mul_one _)
  have key : p.δ * (K : ℚ) = (p.D : ℚ) * r p.b := by
    rw [hk,← p.finish]
    ring
  have dur : p.δ ≤ (p.D : ℚ) := by
    have h1 : (1 : ℚ) ≤ K := by exact_mod_cast kp
    exact (le_mul_of_one_le_right p.duration.le h1).trans (key.le.trans
      ((mul_le_mul_of_nonneg_left (hr p.b).2 dp.le).trans_eq (mul_one _)))
  have scale {a : ℚ} (ha : Grid p.D a) : Grid (Q*K) (p.δ*a) := by
    obtain ⟨z,hz⟩ := (hr p.b).1
    obtain ⟨t,ht⟩ := ha
    refine ⟨z*t,?_⟩
    rw [Nat.cast_mul,hz,ht,Nat.cast_mul,← p.finish,hk]
    ring
  refine ⟨K,kp,kle,hk,?_,?_⟩
  · intro i
    have hn := mul_nonneg p.duration.le ((p.rate i).nonneg p.pos)
    exact ⟨((hr i).1.refine K).sub (scale (p.rate i)) (p.served i),
      (sub_le_self _ hn).trans (hr i).2⟩
  · intro y hy
    obtain ⟨a,ha,h8,rfl⟩ : ∃ a : ℚ, Grid p.D a ∧ a ≤ 8 ∧ y = p.δ*a := by
      rcases List.mem_cons.mp hy with h|h
      · exact ⟨1,Grid.one _,by norm_num,by rw [h,mul_one]⟩
      · obtain ⟨a,hmem,eq⟩ := List.mem_map.mp h
        exact ⟨a,(p.weights _ hmem).1,(p.weights _ hmem).2,eq.symm⟩
    refine ⟨scale ha,?_⟩
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul (dur.trans (Nat.cast_le.mpr p.small)) h8 (ha.nonneg p.pos)
      (Nat.cast_nonneg _)

/-- Every prefix of a run from unit demands. The output list includes
one clock duration per phase in addition to the scaled weights. -/
inductive Prefix (n B : ℕ) : ℕ → (Fin n → ℚ) → List ℚ → Prop where
  | initial : Prefix n B 0 (fun _ => 1) []
  | step {k : ℕ} {r : Fin n → ℚ} {out : List ℚ} (prev : Prefix n B k r out) (p : Step B r) :
      Prefix n B (k+1) p.next (p.record ++ out)

/-- The certificate applies to partial schedules and to completed ones. -/
theorem prefix_den (h : Prefix n B k r out) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2^(k*B) ∧ (∀ i, Grid Q (r i) ∧ r i ≤ 1) ∧
      ∀ y ∈ out, Grid Q y ∧ y ≤ ((2^B*8 : ℕ) : ℚ) := by
  induction h with
  | initial => exact ⟨1,by decide,by simp,fun _ => ⟨Grid.one 1,le_rfl⟩,by simp⟩
  | @step k r out _ p ih =>
    obtain ⟨Q,hp,hq,hr,ho⟩ := ih
    obtain ⟨K,kp,kle,_,newR,newO⟩ := phase_den p hr
    refine ⟨Q*K,Nat.mul_pos hp kp,?_,newR,?_⟩
    · rw [Nat.succ_mul,pow_add]
      exact Nat.mul_le_mul hq (kle.trans p.small)
    · intro y hy
      rcases List.mem_append.mp hy with hnew|hold
      · exact newO y hnew
      · exact ⟨(ho y hold).1.refine K,(ho y hold).2⟩

def active (r : Fin n → ℚ) := univ.filter fun i => 0 < r i

theorem prefix_length (h : Prefix n B k r out) :
    k + (active r).card ≤ n ∧ out.length ≤ k*(n+2) := by
  induction h with
  | initial => simp [active]
  | @step k r out _ p ih =>
    have sub : active p.next ⊆ active r := by
      intro i hi
      have hp := (mem_filter.mp hi).2
      have nn := mul_nonneg p.duration.le ((p.rate i).nonneg p.pos)
      exact mem_filter.mpr ⟨mem_univ _,hp.trans_le (sub_le_self _ nn)⟩
    have lt : (active p.next).card < (active r).card := by
      have pos := mul_pos p.duration p.positive
      rw [p.finish] at pos
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨p.b,mem_filter.mpr ⟨mem_univ _,pos⟩,by simp [active,Step.next,p.finish]⟩)
    refine ⟨by omega,?_⟩
    have := p.count
    simp only [List.length_append,Step.record,List.length_cons,List.length_map,Nat.succ_mul]
    omega

/-- Each output value, including every clock duration, is represented by
a numerator of at most (n+1)B+4 bits. The denominator and each residual
numerator have at most nB+1 bits. -/
theorem encoding (h : Prefix n B k r out) :
    k ≤ n ∧ out.length ≤ n*(n+2) ∧
    ∃ Q : ℕ, 0 < Q ∧ Q < 2^(n*B+1) ∧
      (∀ i, ∃ a : ℕ, a < 2^(n*B+1) ∧ (a : ℚ) = Q * r i) ∧
      ∀ y ∈ out, ∃ a : ℕ, a < 2^((n+1)*B+4) ∧ (a : ℚ) = Q * y := by
  obtain ⟨hk,ho⟩ := prefix_length h
  have kn : k ≤ n := by omega
  obtain ⟨Q,hp,hq,hr,hout⟩ := prefix_den h
  have hQ := hq.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B kn))
  have hQ' : Q < 2^(n*B+1) := hQ.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨kn,ho.trans (Nat.mul_le_mul_right _ kn),Q,hp,hQ',?_,?_⟩
  · intro i
    obtain ⟨⟨a,ha⟩,le⟩ := hr i
    have small : a ≤ Q := by
      rw [← Nat.cast_le (α := ℚ),ha]
      exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg Q)).trans_eq (mul_one _)
    exact ⟨a,small.trans_lt hQ',ha⟩
  · intro y hy
    obtain ⟨⟨a,ha⟩,le⟩ := hout y hy
    have small : a ≤ Q * (2^B * 8) := by
      rw [← Nat.cast_le (α := ℚ),ha,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg Q)
    refine ⟨a,?_,ha⟩
    calc
      a ≤ 2^(n*B) * (2^B * 8) := small.trans (Nat.mul_le_mul_right _ hQ)
      _ = 2^((n+1)*B+3) := by rw [Nat.succ_mul,pow_add,pow_add,mul_assoc]; rfl
      _ < 2^((n+1)*B+4) := Nat.pow_lt_pow_right (by decide) (by omega)

end RectRound.PhaseBits
