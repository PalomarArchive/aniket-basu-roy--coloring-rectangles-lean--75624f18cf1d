module

public import RectRound.Results

@[expose] public section

/-! Consequences and boundary tests for the public statements. -/
namespace RectRound
open Finset ColoringRectangles Compression
noncomputable section
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Compression.Rect α)

theorem fractional_lower {k : ℕ} (h : Proper R k) : chiF R ≤ (k:ℝ) := by
  obtain ⟨c,g⟩ := h
  let f : Cover (points R) univ := {
    d := k
    set := fun i => univ.filter fun v => c v = i
    wt := fun _ => 1
    sub := fun _ => subset_univ _
    ind := fun i => (indep_iff R _).mpr (by
      intro x hx y hy ne meet
      exact g x y ne meet ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    nn := fun _ => zero_le_one
    covers := by intro v _; simp }
  have lo : BddBelow (Set.range fun a : Cover (points R) univ => a.cost) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a,rfl⟩
    exact sum_nonneg fun i _ => a.nn i
  have cst : f.cost = (k:ℝ) := by simp [Cover.cost,f]
  exact (csInf_le lo (Set.mem_range_self f)).trans cst.le

/-- This is the high-depth regime only. k may in particular be optimal. -/
theorem high_depth [NeZero n] (O : Packing (points R) (201/100))
    (high : 22 * Real.log n ≤ (depth (points R) univ : ℝ))
    {k : ℕ} (opt : Proper R k) :
    Proper R (explicitCost (points_span R) O) ∧
      explicitCost (points_span R) O < 99*k := by
  obtain ⟨ha,hb⟩ := corollary5 R O
  have hc : (depth (points R) univ : ℝ) ≤ chiF R := depth_le_chi _
  have hd := fractional_lower R opt
  have he : (explicitCost (points_span R) O : ℝ) < 99*(k:ℝ) := by
    linarith only [high,hb,hc,hd,Real.log_natCast_nonneg n]
  exact ⟨ha,by exact_mod_cast he⟩

theorem empty_residual : Colors (points R) ∅ 0 := by
  have a := finish_rect R ∅
  have eq : depth (points R) ∅ = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun _ _ => by simp [size]
  simpa [eq] using a

/-- All indices can coincide and every side can have length zero. -/
def dot (n : ℕ) : Fin n → Compression.Rect ℕ := fun _ => ⟨0,0,0,0,le_rfl,le_rfl⟩

theorem duplicate_points (n : ℕ) [NeZero n] : chiF (dot n) = (n:ℝ) := by
  have h : size (points (dot n)) univ (0,0) = n := by
    have e : points (dot n) (0,0) = univ := by
      ext i
      simp [mem_points,dot,Rect.atPoint]
    unfold size
    rw [e, inter_univ, card_fin]
  have le := size_le (points (dot n)) univ (0,0)
  rw [h] at le
  exact le_antisymm (chi_le _) ((Nat.cast_le.mpr le).trans (depth_le_chi _))

theorem singleton : ∃ k : ℕ, Proper (dot 1) k ∧ k < 55 := by
  obtain ⟨k,h,g⟩ := corollary5_exists (dot 1)
  rw [duplicate_points] at g
  norm_num at g
  exact ⟨k,h,by exact_mod_cast g⟩

def corner (i : Fin 2) : Compression.Rect ℕ :=
  ⟨i.val,i.val+1,i.val,i.val+1,Nat.le_succ _,Nat.le_succ _⟩

theorem corner_contact : ¬ Indep (points corner) univ := by
  intro h
  have m : (corner 0).meets (corner 1) :=
    ⟨1,1,by unfold Rect.atPoint; decide,by unfold Rect.atPoint; decide⟩
  exact (indep_iff corner _).mp h 0 (mem_univ _) 1 (mem_univ _) (by decide) m

end
end RectRound
