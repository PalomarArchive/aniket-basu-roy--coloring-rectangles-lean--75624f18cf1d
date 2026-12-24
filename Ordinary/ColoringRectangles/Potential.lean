module

public import Std

@[expose] public section

/-!
A denominator-cleared proof of the finite-horizon potential step.
All powers, including the padding factors, are exact naturals.
A row records a residual clique's size before a step, a single hit or no
hit, and the exponent needed to bring its contribution to a common scale.
-/
namespace ColoringRectangles.Potential

theorem tangent (B d n : Nat) :
    (B+d)^(n+1) ≤ B^(n+1) + d*(n+1)*(B+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_right (B+d) ih
    have h₂ := Nat.mul_le_mul_right d
      (Nat.pow_le_pow_left (Nat.le_add_right B d) (n+1))
    calc
      (B+d)^(n+1+1) = (B+d)^(n+1)*(B+d) := Nat.pow_succ _ _
      _ ≤ (B^(n+1) + d*(n+1)*(B+d)^n)*(B+d) := h₁
      _ = B^(n+1)*B + B^(n+1)*d + d*(n+1)*(B+d)^(n+1) := by
        rw [Nat.add_mul, Nat.mul_add (B^(n+1)), Nat.mul_assoc (d*(n+1)),
            ← Nat.pow_succ (B+d) n]
      _ ≤ B^(n+1)*B + (B+d)^(n+1)*d + d*(n+1)*(B+d)^(n+1) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left h₂ _) _
      _ = B^(n+1+1) + d*(n+1+1)*(B+d)^(n+1) := by
        rw [Nat.pow_succ B (n+1), Nat.mul_succ d (n+1), Nat.add_mul,
            Nat.mul_comm ((B+d)^(n+1)) d]
        omega

structure Row where
  size : Nat
  hit : Nat
  pad : Nat
  atMostOne : hit ≤ 1
  available : hit ≤ size

def weight (A D : Nat) (x : Row) : Nat :=
  A^(x.size-1) * D^x.pad

def before (B D : Nat) (x : Row) : Nat := B^x.size * D^x.pad

def afterStep (A D : Nat) (x : Row) : Nat :=
  A^(x.size-x.hit) * D^(x.pad+x.hit)

theorem oneRow (A B D d e : Nat) (ha : A = B+d) (hb : A = D+e) (x : Row) :
    afterStep A D x + e*(x.hit * weight A D x)
      ≤ before B D x + d*(x.size * weight A D x) := by
  obtain ⟨z,h,p,hone,hsize⟩ := x
  cases z with
  | zero =>
    have : h = 0 := by omega
    simp [this, afterStep, before]
  | succ n =>
    have ht : A^(n+1) ≤ B^(n+1) + d*(n+1)*A^n := by
      rw [ha]
      exact tangent B d n
    have ht' := Nat.mul_le_mul_right (D^p) ht
    rw [Nat.add_mul] at ht'
    rcases (show h = 0 ∨ h = 1 by omega) with h0|h1
    · subst h
      simp only [afterStep, before, weight, Nat.sub_zero, Nat.add_zero,
        Nat.zero_mul, Nat.mul_zero, Nat.succ_sub_one]
      simpa only [Nat.mul_assoc] using ht'
    · subst h
      simp only [afterStep, before, weight, Nat.succ_sub_one, Nat.one_mul]
      have eq : A^n * D^(p+1) + e*(A^n*D^p) = A^(n+1)*D^p := by
        rw [Nat.pow_succ D, Nat.pow_succ A]
        conv => rhs; rw [hb]
        rw [Nat.mul_add, Nat.add_mul]
        simp only [← hb, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [eq]
      simpa only [Nat.mul_assoc] using ht'

theorem batch (A B D d e : Nat) (ha : A = B+d) (hb : A = D+e) (xs : List Row) :
    (xs.map (afterStep A D)).sum + e*(xs.map fun x => x.hit * weight A D x).sum
      ≤ (xs.map (before B D)).sum + d*(xs.map fun x => x.size * weight A D x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hr := oneRow A B D d e ha hb x
    omega

/-- Use D^N as the common denominator, with pad = N - size.
The gain hypothesis is precisely the weight guarantee from the independent set
oracle after clearing denominators. No assumption about the geometry is used. -/
theorem potentialStep (A B D d e : Nat) (ha : A = B+d) (hb : A = D+e)
    (xs : List Row)
    (gain : d*(xs.map fun x => x.size * weight A D x).sum ≤
            e*(xs.map fun x => x.hit * weight A D x).sum) :
    (xs.map (afterStep A D)).sum ≤ (xs.map (before B D)).sum := by
  have := batch A B D d e ha hb xs
  omega

end ColoringRectangles.Potential

