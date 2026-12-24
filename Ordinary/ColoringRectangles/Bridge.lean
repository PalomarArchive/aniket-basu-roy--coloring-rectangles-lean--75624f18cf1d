module

public import ColoringRectangles.Palette
public import ColoringRectangles.Lemma12
public import ColoringRectangles.Traversal

@[expose] public section

/-!
# Supplying all the inputs of the allocation tree

Raw slots are half-open intervals on the naturals. The nonnegativity
result precedes conversion from signed shifted cells. No price vector,
load bound, or sparsity estimate is a hypothesis of the construction.
-/
namespace ColoringRectangles.Bridge
open Layer Geometry WitnessBridge Assignment
noncomputable section
open Classical
variable {α : Type} {F : Family α} {P : α → Placed} {w : Nat} {i : α}

def Ranked (F : Family α) : Prop :=
  ∀ i ∈ F.L, ∀ t ∈ F.L, i ≠ t → RankedPair (F.R i) (F.R t)

/-- Lemma 12 for the placements produced by the actual sweep. -/
theorem lemma12 (F : Family α) (rank : Ranked F) :
    Lemma12.Split F (placement F) (Lemma12.pay (placement F)) :=
  Lemma12.totalCharge (aligned F) (fun t ht i hi => rank i hi t ht) (schedule F rank)

theorem rect_eq (F : Family α) : (fun i => (placement F i).rect) = F.R := by
  funext i
  unfold placement
  generalize F.n+1 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sweep]
    unfold step
    split
    · split
      · rfl
      · split
        · rfl
        · exact ih
    · exact ih

def interval (P : α → Placed) (i : α) : Ordinary.Window :=
  ⟨(P i).start.toNat, max 1 (P i).size, by omega⟩

theorem size (a : Alignment F P) (hi : i ∈ F.L) :
    (interval P i).size = (P i).size := Nat.max_eq_right (a.positive hi)

theorem divisible (a : Alignment F P) (d : Execution.Decisions F P) (hi : i ∈ F.L) :
    (interval P i).size ∣ (interval P i).start := by
  rw [size a hi]
  change (P i).size ∣ (P i).start.toNat
  have e := (Palette.shifted a d).offset i hi
  simp only [Witness.start] at e
  rcases e with eq|⟨eq,_⟩
  · rw [eq,← Nat.add_mul]
    exact Nat.dvd_mul_left ..
  · have same := congrArg (fun n => n % (P i).size) eq
    simp only [Nat.add_mul_mod_self_right, Nat.mul_mod_left] at same
    exact Nat.dvd_iff_mod_eq_zero.mpr same

theorem bounds {J K : Ordinary.Window} (h : J.inside K) :
    K.start ≤ J.start ∧ J.start + J.size ≤ K.start + K.size := by
  have p := J.pos
  have lo := h J.start ⟨Nat.le_refl _,by omega⟩
  have hi := h (J.start+J.size-1) ⟨by omega,by omega⟩
  exact ⟨lo.1,by have := hi.2; omega⟩

theorem sameCount (l : List α) (p : α → Prop) : Ordinary.count l p = Totals.count l p :=
  (Totals.count_eq l p).symm

theorem density (a : Alignment F P) (d : Execution.Decisions F P) (hi : i ∈ F.L) (x y : Nat) :
    Ordinary.count F.L (fun j => (P j).rect.atPoint x y ∧ (interval P j).inside (interval P i))
      ≤ 96*(interval P i).size := by
  obtain ⟨c,hc⟩ := divisible a d hi
  rw [Nat.mul_comm] at hc
  obtain ⟨k,hk⟩ := a.dyadic hi
  rw [sameCount]
  apply Nat.le_of_lt
  apply Palette.paletteDepth (c:=c) (x:=x) (v:=y) a d ((size a hi).trans hk)
  intro j hj h
  have b := bounds h.2
  rw [hc, size a hj] at b
  rw [← a.rect j hj]
  exact ⟨h.1,b⟩

def data (F : Family α) (rank : Ranked F) (nd : F.L.Nodup)
    (depth : Ordinary.Depth F.R F.L w) : Traversal.Data (placement F) F.L w := by
  have a := aligned F
  have d := decisions F
  refine ⟨interval (placement F),nd,fun _ hi => (size a hi).symm,?_,
    fun _ hi => divisible a d hi,?_,?_,fun _ hi _ hj _ => Lemma12.tie a hi hj,
    fun i hi => Lemma12.row a hi (schedule F rank i hi),
    fun _ hi x y _ => density a d hi x y⟩
  · intro i hi
    rw [size a hi]
    exact a.dyadic hi
  · intro i hi
    have dep : ∀ x y, Totals.count F.L (fun i => (F.R i).atPoint x y) ≤ w :=
      fun x y => by rw [← sameCount]; exact depth x y
    have hi' := Palette.palette a d dep i hi
    rw [size a hi,Nat.add_comm 2 w]
    exact hi'
  · intro i hi j hj x ei ej
    unfold Ordinary.Window.has at ei ej
    rw [size a hi] at ei
    rw [size a hj] at ej
    have pi := Palette.nonneg a d hi
    have pj := Palette.nonneg a d hj
    simp only [interval] at ei ej
    unfold Overlap
    constructor <;> omega

theorem makeFamily {l : List α} {R : α → Rect} (depth : Ordinary.Depth R l w) :
    ∃ F : Family α, F.L = l ∧ F.R = R ∧ F.n = w := by
  apply familyExists
  intro x y
  rw [← sameCount]
  exact Nat.le_trans (depth x y) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem finNodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_finRange,List.getElem_finRange]
  intro eq
  have e : i = j := congrArg Fin.val eq
  omega

end
end ColoringRectangles.Bridge
