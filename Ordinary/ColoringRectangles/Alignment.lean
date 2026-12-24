module

public import ColoringRectangles.Row
public import ColoringRectangles.CellBridge
public import ColoringRectangles.Corners

@[expose] public section

/-!
# Alignment of signed placements with the witness labels

A placement records a scale along the dyadic chain above the initial
scale, the unshifted cell index, and the mark at its initial height.
These data suffice for every corner and mark row, including sublists.
-/
namespace ColoringRectangles
open Geometry
variable {α : Type}

/-- Compatibility of assignments with the fixed input family. -/
structure Alignment (F : WitnessBridge.Family α) (P : α → Geometry.Placed) : Prop where
  rect : ∀ i ∈ F.L, (P i).rect = F.R i
  size : ∀ i ∈ F.L, ∃ h ≤ F.n, (P i).size = 2^h
  cell : ∀ i ∈ F.L, (P i).cell = WitnessBridge.cell F i (P i).size
  mark : ∀ i ∈ F.L, (P i).mark = F.y i
  init : ∀ i ∈ F.L, F.r i ≤ (P i).size
  base : ∀ i ∈ F.L, (P i).base = true ↔ F.r i = (P i).size

namespace Alignment
variable {F : WitnessBridge.Family α} {P : α → Placed} {t : α} {L : List α}

theorem dyadic (a : Alignment F P) (ht : t ∈ F.L) : Row.Dyadic (P t) := by
  obtain ⟨h,_,e⟩ := a.size t ht
  exact ⟨h,e⟩

theorem positive (a : Alignment F P) (ht : t ∈ F.L) : 0 < (P t).size := by
  obtain ⟨h,e⟩ := a.dyadic ht
  rw [e]
  exact Nat.pow_pos (by decide)

theorem labelled (a : Alignment F P) (ht : t ∈ F.L) : (P t).labelled (F.lab t) :=
  ⟨a.positive ht, a.cell t ht⟩


theorem negative (a : Alignment F P) (ht : t ∈ F.L) (h : (P t).sign = false) :
    F.r t < (P t).size := by
  have le := a.init t ht
  have ne : F.r t ≠ (P t).size := by
    intro he
    have sign := (P t).positiveBase ((a.base t ht).mpr he)
    simp [sign] at h
  omega

/-- Strict dyadic ratios below 16 are exactly 2, 4 and 8. -/
theorem smaller {T S : Placed} (ht : Row.Dyadic T) (hs : Row.Dyadic S)
    (lt : T.size < S.size) :
    (∃ u ∈ [2,4,8], S.size = u*T.size) ∨
      (∃ u : Nat, 16 ≤ u ∧ S.size = u*T.size) := by
  rcases Row.dyadicRatio ht hs (Nat.le_of_lt lt) with ⟨u,h,e⟩|⟨r,h,e⟩
  · rcases List.mem_cons.mp h with rfl|h
    · rw [Nat.one_mul] at e
      omega
    · exact Or.inl ⟨u,h,e⟩
  · exact Or.inr ⟨2*r,by omega,e⟩

theorem aligned (a : Alignment F P) (ht : t ∈ F.L) {i : α} (hi : i ∈ F.L)
    (ov : Overlap (P i) (P t)) : Corners.Aligned (P t) (P i) (F.lab i) := by
  obtain ⟨pos,hc⟩ := a.labelled hi
  refine ⟨⟨ov.2,ov.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hc,← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.div_mul_le_self _ _)
  · have top := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (F.lab i/(P i).size))
    rw [hc,← Int.natCast_succ,← Int.natCast_mul]
    exact Int.ofNat_lt.mpr top
  · intro lt
    obtain ⟨u,hu,e⟩ : ∃ u, 2 ≤ u ∧ (P t).size = u*(P i).size := by
      rcases smaller (a.dyadic hi) (a.dyadic ht) lt with ⟨u,h,e⟩|⟨u,h,e⟩
      · simp at h
        exact ⟨u,by omega,e⟩
      · exact ⟨u,by omega,e⟩
    exact ⟨⟨u,e⟩,e ▸ Nat.mul_le_mul_right _ hu⟩
  · intro lt top
    rcases smaller (a.dyadic ht) (a.dyadic hi) lt with yes | ⟨u,hu,e⟩
    · exact yes
    · rw [e] at top
      exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_right _ hu) top)

/-- Alignment implies the local corner and mark hypotheses for every
sublist whose signed slots overlap the target. -/
theorem bounds (a : Alignment F P) (ht : t ∈ F.L) (sub : L.Sublist F.L)
    (over : ∀ i ∈ L, Geometry.Overlap (P i) (P t)) :
    Corners.Bounds L P (P t) := by
  obtain ⟨h,e⟩ := a.dyadic ht
  exact ⟨a.positive ht, fun i => (F.lab i : Int),
    fun i hi => a.aligned ht (sub.subset hi) (over i hi),
    CellBridge.single F P sub a.rect (fun _ hi => a.positive hi) a.init
      (fun _ hi => a.negative hi) e⟩


theorem strict (a : Alignment F P) {i : α} (hi : i ∈ F.L) (ht : t ∈ F.L)
    (cross : Cross true (P i).rect (P t).rect) : F.lab i < F.lab t := by
  rw [a.rect i hi, a.rect t ht] at cross
  obtain ⟨lo,hi'⟩ := Witness.strict F.labels hi ht cross
  exact Nat.lt_of_lt_of_le lo hi'

theorem ordered (a : Alignment F P) (ht : t ∈ F.L) {i : α} (hi : i ∈ F.L)
    {u : Nat} (eq : (P i).size = u*(P t).size) : Row.Ordered (P t) (P i) u :=
  Row.orderedOfLabels (a.labelled hi) (a.labelled ht) eq (a.strict hi ht) (a.strict ht hi)

end Alignment
end ColoringRectangles
