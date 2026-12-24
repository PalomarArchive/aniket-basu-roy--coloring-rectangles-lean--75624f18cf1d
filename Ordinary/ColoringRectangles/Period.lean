module

public import ColoringRectangles.Charge

@[expose] public section

/-!
# Periodicity of the geometric charge bound

The 512-case calculation is extended to all nonnegative label indices.
The translation lemmas for slots use integer (floor) division and apply
also to negative slot indices. The proof includes duplicate removal,
deletion of strict subcells, and both refinements of the promotion count.
-/

namespace ColoringRectangles.Charge

private theorem containsMap {α : Type} [BEq α] [LawfulBEq α] (f : α → α)
    (hf : ∀ x y, f x = f y → x = y) (xs : List α) (x : α) :
    (xs.map f).contains (f x) = xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨y,h,he⟩
    exact (hf y x he) ▸ h
  · intro h
    exact ⟨x,h,rfl⟩

private theorem mapDups {α : Type} [BEq α] [LawfulBEq α] (f : α → α)
    (hf : ∀ x y, f x = f y → x = y) (xs : List α) :
    (xs.map f).eraseDups = xs.eraseDups.map f := by
  cases xs with
  | nil => simp
  | cons a tail =>
    have hfilter : ((fun b : α => !(b == f a)) ∘ f) = (fun b => !(b == a)) := by
      funext b
      have he : (f b == f a) = (b == a) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨hf b a, congrArg f⟩
      exact congrArg Bool.not he
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons,
      List.map_cons, List.filter_map, hfilter]
    exact congrArg (List.cons (f a)) (mapDups f hf _)
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def Aligned (z : Int) (n : Nat) : Prop :=
  (n : Int) ≠ 0 ∧ (n : Int) * (z / n) = z

private theorem shiftDiv (a z : Int) {n : Nat} (h : Aligned z n) :
    (a+z) / n = a / n + z / n := by
  have hh := Int.add_mul_ediv_left a (z / (n : Int)) h.1
  rw [h.2] at hh
  exact hh

private def moveCell (z : Int) (c : Cell) : Cell := (c.1, c.2 + z / c.1)
private def moveBucket (z : Int) (b : Bucket) : Bucket := (b.1 + z, b.2)

private theorem moveInj (z : Int) (c h : Cell) :
    moveCell z c = moveCell z h → c = h := by
  rcases c with ⟨n,i⟩
  rcases h with ⟨m,j⟩
  simp [moveCell]
  intro h
  subst m
  omega

private theorem insideMove (z : Int) (c h : Cell)
    (hc : Aligned z c.1) (hh : Aligned z h.1) :
    strictlyInside (moveCell z c) (moveCell z h) = strictlyInside c h := by
  unfold strictlyInside moveCell
  simp only [Int.mul_add, hc.2, shiftDiv _ z hh]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem anyMove (z : Int) (c : Cell) (xs : List Cell)
    (hc : Aligned z c.1) (hx : ∀ h ∈ xs, Aligned z h.1) :
    (xs.map (moveCell z)).any (strictlyInside (moveCell z c)) =
      xs.any (strictlyInside c) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    simp only [List.map_cons, List.any_cons, insideMove z c h hc (hx h (by simp)),
      ih (fun t ht => hx t (List.mem_cons_of_mem h ht))]

private theorem depthMove (z : Int) (bs : List Bucket)
    (hb : ∀ b ∈ bs, Aligned z (2*b.2)) :
    depth (bs.map (moveBucket z)) = depth bs := by
  have he : (bs.map (moveBucket z)).map toCell = (bs.map toCell).map (moveCell z) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b h
    exact Prod.ext rfl (shiftDiv _ _ (hb b h))
  have hc : ∀ c ∈ (bs.map toCell).eraseDups, Aligned z c.1 := by
    intro c h
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    exact hb b hb'
  simp only [depth, he, mapDups _ (moveInj z)]
  rw [List.map_map]
  apply congrArg (fun a : List Nat => 16 * a.sum)
  apply List.map_congr_left
  intro c h
  simp only [Function.comp_apply, anyMove z c _ (hc c h) hc]
  rfl

end ColoringRectangles.Charge

namespace ColoringRectangles.Charge

private theorem cornerDepth (bs bs' : List Bucket)
    (hs : bs' = bs.map (moveBucket 1024))
    (hb : ∀ b ∈ bs, Aligned 1024 (2*b.2)) :
    depth bs' = depth bs := hs ▸ depthMove _ _ hb

private theorem cornerPeriod (i : Int) (d : Bool) :
    cornerMark (i+256) d = cornerMark i d := by
  simp only [cornerMark, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append]
  congr 1
  congr 1
  all_goals
    repeat' first
      | (apply cornerDepth
         · simp [moveBucket] <;> omega
         · simp [List.forall_mem_cons, Aligned])
      | congr 1

end ColoringRectangles.Charge

namespace ColoringRectangles.Charge

private def addShift (z : Int) (k : Int) := k + z

private theorem addShiftInj (z x y : Int) : addShift z x = addShift z y → x = y := by
  unfold addShift
  omega

private theorem binsMove (t z : Int) (d : Bool) (j v : Nat) (h : Aligned z v) :
    bins (t+z) d j v = (bins t d j v).map (addShift (z/v)) := by
  unfold bins
  rw [← mapDups _ (addShiftInj _), List.map_map]
  apply congrArg List.eraseDups
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, addShift]
  rw [show t + z - dir d * (↑j + i) = t - dir d * (↑j + i) + z by omega]
  exact shiftDiv _ _ h

private theorem remMove (t z : Int) (d : Bool) (j v : Nat) (b : Bool) (h : Aligned z v) :
    remaining (t+z) d j v b = (remaining t d j v b).map (addShift (z/v)) := by
  cases b
  · exact binsMove t z d j v h
  simp only [remaining, if_true, binsMove t z d j v h, binsMove t z d 0 v h,
    List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro k _
  simp only [Function.comp_apply, containsMap _ (addShiftInj _)]

private theorem otherMove (t z : Int) (d : Bool) (xs : List Int)
    (h : Aligned z 8) (h' : Aligned (z/8) 2) :
    otherCost (t+z) d (xs.map (addShift (z/8))) = otherCost t d xs := by
  unfold otherCost
  have hd :
      depth ((xs.map (addShift (z/8))).map fun k => (k-2,1)) =
        depth (xs.map fun k => (k-2,1)) := by
    rw [← depthMove (z/8) (xs.map fun k => (k-2,1)) (by
      intro b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact h')]
    rw [List.map_map, List.map_map]
    apply congrArg depth
    apply List.map_congr_left
    intro k _
    simp [addShift,moveBucket]
    omega
  rw [hd]
  congr 1
  split
  · rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,addShift]
    rw [show 3 + (t + z) / 8 - (k + z / 8) = 3 + t / 8 - k by
      have he := shiftDiv t z h
      change (t+z)/8 = t/8 + z/8 at he
      omega]
  · rfl

private theorem emptyMap (z : Int) (xs : List Int) :
    (xs.map (addShift z)).isEmpty = xs.isEmpty := by cases xs <;> rfl

end ColoringRectangles.Charge

namespace ColoringRectangles.Charge

private theorem betaStep (l : Nat) (t z : Int) (d : Bool) (j : Nat) (b : Bool)
    (hz : z % 16 = 0)
    (ih : ∀ k, betaNum l (t/4+z/4) d k true = betaNum l (t/4) d k true) :
    betaNum (l+1) (t+z) d j b = betaNum (l+1) t d j b := by
  have h4 : Aligned z 4 := by
    change (4 : Int) ≠ 0 ∧ 4 * (z/4) = z
    omega
  have h8 : Aligned z 8 := by
    change (8 : Int) ≠ 0 ∧ 8 * (z/8) = z
    omega
  have h2 : Aligned (z/8) 2 := by
    change (2 : Int) ≠ 0 ∧ 2 * (z/8/2) = z/8
    omega
  have e4 : remaining (t+z) d j 4 b = (remaining t d j 4 b).map (addShift (z/4)) :=
    remMove t z d j 4 b h4
  have e8 : remaining (t+z) d j 8 b = (remaining t d j 8 b).map (addShift (z/8)) :=
    remMove t z d j 8 b h8
  have td : (t+z)/4 = t/4 + z/4 := shiftDiv t z h4
  simp only [betaNum, e4, e8, emptyMap, otherMove t z d _ h8 h2, td, List.map_map]
  congr 1
  apply congrArg (fun xs : List Nat => 4 * xs.sum)
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, addShift, ih,
    show t/4 + z/4 - (k + z/4) = t/4 - k by omega]

/-- All recursive levels in the cost at a residue t have period 64.
The second level only needs translations divisible by 16. -/
theorem betaTranslation (t z : Int) (d : Bool) (j : Nat) (b : Bool) (hz : z % 64 = 0) :
    betaNum 2 (t+z) d j b = betaNum 2 t d j b := by
  apply betaStep 1 t z d j b (by omega)
  intro k
  apply betaStep 0 (t/4) (z/4) d k true (by omega)
  intro k'
  rfl

end ColoringRectangles.Charge

namespace ColoringRectangles.Charge

private theorem properShift (q i : Int) (u : Nat) (hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 8) :
    proper (q+256) (i+256) u = proper q i u := by
  have ha : Aligned 256 u := by
    rcases hu with h|h|h|h <;> subst u <;> unfold Aligned <;> decide
  have hq := shiftDiv q 256 ha
  have hi := shiftDiv i 256 ha
  have hj : 2 + (q/(u:Int) + 256/u) - (i/(u:Int) + 256/u) = 2 + q/(u:Int) - i/u := by omega
  by_cases lt : u < 8
  · have hz : (256:Int) / u % 64 = 0 := by
      rcases hu with h|h|h|h
      · subst u; decide
      · subst u; decide
      · subst u; decide
      · omega
    simp only [proper,hq,hi,hj,betaTranslation _ _ _ _ _ hz]
  · simp only [proper,hq,hi,hj,lt,false_and,if_false]

/-- The whole charge expression has period 256 in the target's label index. -/
theorem scaledPeriod (q : Nat) (d : Bool) : scaled (q+256) d = scaled q d := by
  have eq : ((q+256 : Nat) : Int) = (q : Int) + 256 := by omega
  have ei : (q : Int) + 256 + 2 * dir d = (q : Int) + 2 * dir d + 256 := by omega
  simp only [scaled,eq,ei,cornerPeriod]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  exact properShift _ _ u (by simpa using hu)

theorem scaledResidue (q : Nat) (d : Bool) : scaled q d = scaled (q % 256) d := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h : q < 256
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k,hk⟩ : ∃ k, q = k+256 := ⟨q-256, by omega⟩
      rw [hk,scaledPeriod,Nat.add_mod_right]
      exact ih k (by omega)

theorem unrestrictedPeak (q : Nat) (d : Bool) : scaled q d ≤ peak := by
  rw [scaledResidue]
  exact charge_le_peak _ (Nat.mod_lt _ (by decide)) d

/-- The strict bound holds for every label, with no residue hypothesis. -/
theorem unrestricted (q : Nat) (d : Bool) : 5 * scaled q d < 18493 * D :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 (unrestrictedPeak q d)) peak_fraction.2

end ColoringRectangles.Charge
