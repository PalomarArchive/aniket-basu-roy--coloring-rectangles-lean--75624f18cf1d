module

public import RectRound.GrundyOrder
public import ColoringRectangles.Credit

@[expose] public section

/-!
# The simultaneous credit step

Use the integer-scaled penalties from `ColoringRectangles.Credit`.
A position takes the maximum increment offered by the covered live
positions. This is the nearest-covered-distance rule since gain is
antitone. Sides below use the old neighbors for every update, even
when several consecutive live positions disappear.
-/
namespace RectRound.Grundy
open Finset ColoringRectangles.Credit
noncomputable section

def gain (a b N : ℕ) : ℕ → ℤ
  | 0 => ↑(b^N)
  | n+1 => -↑(penalty a b N n)

theorem gain_nonpos (a b N n : ℕ) : gain a b N (n+1) ≤ 0 := by
  rw [gain]
  omega

theorem gain_anti (a b N : ℕ) {i j : ℕ} (h : i ≤ j) :
    gain a b N j ≤ gain a b N i := by
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have := gain_nonpos a b N j
      change _ ≤ (↑(b^N) : ℤ)
      omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [gain, gain]
      have := penaltyMono a b N i j (by omega)
      omega

theorem gain_near (a b N : ℕ) {i : ℕ} (h : i ≤ 1) :
    0 ≤ gain a b N i := by
  have := gain_anti a b N h
  change -(↑(penalty a b N 0) : ℤ) ≤ _ at this
  rw [penalty] at this
  omega

variable {α : Type} [LinearOrder α] {S T U F : Finset α} {x y z : α}

def inc (a b N : ℕ) (T : Finset α) (hf : F.Nonempty) (x : α) : ℤ :=
  F.sup' hf (fun y => gain a b N (gap T x y))

theorem inc_ge (a b N : ℕ) (T : Finset α) (hf : F.Nonempty)
    (x : α) (hy : y ∈ F) : gain a b N (gap T x y) ≤ inc a b N T hf x :=
  le_sup' (fun t => gain a b N (gap T x t)) hy

theorem inc_hit (a b N : ℕ) (T : Finset α) (hf : F.Nonempty) (hx : x ∈ F) :
    inc a b N T hf x = ↑(b^N) := by
  apply le_antisymm
  · exact sup'_le hf _ fun y _ => gain_anti a b N (Nat.zero_le _)
  · have := inc_ge a b N T hf x hx
    simpa [gap,gain] using this

/-- The left side is `true`, the right side `false`. -/
def Neighbor (T : Finset α) (x : α) (d : Bool) (y : α) : Prop :=
  y ∈ T ∧ (if d then rank T y + 1 = rank T x else rank T x + 1 = rank T y)

theorem Neighbor.unique {d : Bool}
    (h : Neighbor T x d y) (h' : Neighbor T x d z) : y = z := by
  apply rank_inj h.1 h'.1
  have h₁ := h.2
  have h₂ := h'.2
  cases d <;> simp at h₁ h₂ <;> omega

theorem Neighbor.persists {d : Bool} (h : Neighbor T x d y)
    (sub : U ⊆ T) (hx : x ∈ U) (hy : y ∈ U) : Neighbor U x d y := by
  refine ⟨hy, ?_⟩
  cases d
  · exact consecutive_sub sub hx hy h.2
  · exact consecutive_sub sub hy hx h.2

/-- Missing neighbors have credit zero. -/
def side (T : Finset α) (x : α) (d : Bool) (c : α → ℤ) : ℤ := by
  classical
  exact if h : ∃ y, Neighbor T x d y then c h.choose else 0

theorem side_eq {d : Bool} (c : α → ℤ) (h : Neighbor T x d y) :
    side T x d c = c y := by
  unfold side
  split
  · rename_i h'
    rw [h'.choose_spec.unique h]
  · rename_i h'
    exact (h' ⟨y,h⟩).elim

theorem side_bounds (T : Finset α) (x : α) (d : Bool) (c : α → ℤ)
    {l r : ℤ} (h0 : l ≤ 0 ∧ 0 ≤ r) (hc : ∀ y ∈ T, l ≤ c y ∧ c y ≤ r) :
    l ≤ side T x d c ∧ side T x d c ≤ r := by
  unfold side
  split
  · rename_i h
    exact hc _ h.choose_spec.1
  · exact h0

def pot (a b : ℕ) (T : Finset α) (x : α) (c : α → ℤ) : ℤ :=
  potential a b (c x) (side T x true c) (side T x false c)

def prune (T : Finset α) (c δ : α → ℤ) : Finset α :=
  T.filter fun t => 0 ≤ c t + δ t

omit [LinearOrder α] in
theorem prune_sub (T : Finset α) (c δ : α → ℤ) : prune T c δ ⊆ T := filter_subset _ _

theorem side_nn (T : Finset α) (x : α) (d : Bool) (c δ : α → ℤ) :
    0 ≤ side (prune T c δ) x d (fun y => c y + δ y) := by
  unfold side
  split
  · rename_i h
    exact (mem_filter.mp h.choose_spec.1).2
  · exact le_rfl

def change (T : Finset α) (x : α) (d : Bool) (c δ : α → ℤ) :=
  side (prune T c δ) x d (fun y => c y + δ y) - side T x d c

/-- If an old neighbor is lost, its provisional credit was negative.
Its replacement has nonnegative credit. -/
theorem change_ge {d : Bool} {c δ : α → ℤ} (hx : x ∈ prune T c δ)
    (h : Neighbor T x d y) : δ y ≤ change T x d c δ := by
  unfold change
  rw [side_eq c h]
  by_cases hn : 0 ≤ c y + δ y
  · have nh := h.persists (prune_sub T c δ) hx (mem_filter.mpr ⟨h.1,hn⟩)
    rw [side_eq _ nh]
    omega
  · have := side_nn T x d c δ
    omega

/-- Every side, missing or present, admits this crude lower bound. -/
theorem change_far (a b N : ℕ) {c : α → ℤ} (hf : F.Nonempty)
    (hx : x ∈ prune T c (inc a b N T hf)) (hy : y ∈ F) (d : Bool) :
    gain a b N (gap T x y + 1) ≤ change T x d c (inc a b N T hf) := by
  by_cases h : ∃ z, Neighbor T x d z
  · obtain ⟨z,hz⟩ := h
    have near : gap T z y ≤ gap T x y + 1 := by
      have hs := hz.2
      unfold gap
      cases d <;> simp at hs <;> omega
    exact (gain_anti a b N near).trans
      ((inc_ge a b N T hf z hy).trans (change_ge hx hz))
  · have nil : side T x d c = 0 := by
      unfold side
      exact dif_neg h
    unfold change
    rw [nil, Int.sub_zero]
    exact (gain_nonpos _ _ _ _).trans (side_nn _ _ _ _ _)

theorem pot_change (a b : ℕ) (T : Finset α) (x : α) (c δ : α → ℤ) :
    pot a b (prune T c δ) x (fun z => c z + δ z) =
      pot a b T x c + ↑(a*a+b*b)*δ x -
        ↑(a*b)*(change T x true c δ + change T x false c δ) := by
  unfold pot potential change
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-- The actual simultaneous update satisfies the three local row inequalities. -/
theorem stepRow (a b : ℕ) (sub : T ⊆ S) (hf : F.Nonempty) (hft : F ⊆ T)
    {c : α → ℤ} (hx : x ∈ prune T c (inc a b (S.card+2) T hf)) :
    Row a b (S.card+2) (pot a b T x c)
      (pot a b (prune T c (inc a b (S.card+2) T hf)) x
        (fun z => c z + inc a b (S.card+2) T hf z))
      (if x ∈ F then 1 else 0) := by
  let N := S.card+2
  let δ := inc a b N T hf
  let L := change T x true c δ
  let R := change T x false c δ
  have hxt := (mem_filter.mp hx).1
  have eq := pot_change a b T x c δ
  change Row a b N _ (pot a b (prune T c δ) x (fun z => c z + δ z)) _
  by_cases h : x ∈ F
  · rw [if_pos h]
    have hit : δ x = ↑(b^N) := inc_hit _ _ _ _ _ h
    have hl : 0 ≤ L := (gain_near a b N (show gap T x x + 1 ≤ 1 by simp [gap])).trans
      (change_far a b N hf hx h true)
    have hr : 0 ≤ R := (gain_near a b N (show gap T x x + 1 ≤ 1 by simp [gap])).trans
      (change_far a b N hf hx h false)
    apply Row.hit _ _ L R hl hr
    rw [eq, hit, Int.natCast_mul (a*a+b*b)]
  · rw [if_neg h]
    obtain ⟨y,hy,hm⟩ := F.exists_mem_eq_sup' hf (fun z => gain a b N (gap T x z))
    have miss : δ x = gain a b N (gap T x y) := hm
    have hne : x ≠ y := fun hxy => h (hxy ▸ hy)
    obtain ⟨z,hz,dir,dist⟩ := toward hxt (hft hy) hne
    have hnear : gain a b N (gap T z y) ≤ L ∨ gain a b N (gap T z y) ≤ R := by
      have h' := inc_ge a b N T hf z hy
      rcases dir with dir|dir
      · exact Or.inl (h'.trans (change_ge hx (d := true) ⟨hz,dir⟩))
      · exact Or.inr (h'.trans (change_ge hx (d := false) ⟨hz,dir⟩))
    have hl : gain a b N (gap T x y+1) ≤ L := change_far a b N hf hx hy true
    have hr : gain a b N (gap T x y+1) ≤ R := change_far a b N hf hx hy false
    obtain ⟨l,r,closer,farther,sum⟩ :
        ∃ l r, gain a b N (gap T z y) ≤ l ∧ gain a b N (gap T x y+1) ≤ r ∧
          L+R=l+r := by
      rcases hnear with h'|h'
      · exact ⟨L,R,h',hr,rfl⟩
      · exact ⟨R,L,h',hl,Int.add_comm _ _⟩
    change _ = _ + _ - _ * (L+R) at eq
    rw [sum, miss, ← dist] at eq
    rw [← dist] at farther
    have bound := gap_le sub z y
    cases hd : gap T z y with
    | zero =>
      rw [hd, gain] at closer
      rw [hd, gain] at farther
      rw [hd, gain, penalty] at eq
      apply Row.nextTo _ _ l r (by unfold N;omega) closer farther
      simpa using eq.le
    | succ n =>
      rw [hd, gain] at closer
      rw [hd, gain] at farther
      rw [hd, gain] at eq
      apply Row.far _ _ l r n (by unfold N;omega) closer farther
      rw [Int.natCast_mul (a*a+b*b)]
      rw [Int.mul_neg] at eq
      omega

end
end RectRound.Grundy
