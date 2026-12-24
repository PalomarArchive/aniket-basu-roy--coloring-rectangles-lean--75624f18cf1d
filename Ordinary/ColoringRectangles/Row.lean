module

public import ColoringRectangles.Recurrence
public import ColoringRectangles.Period

@[expose] public section

/-!
# Retained charges at one target in Lemma 12

The target is T. Larger partners S have slot index floor(T.slot/u),
where u is the ratio of the lengths. Small proper sources are classified
using the crossing order. Large retained sources are counted at 2W.
-/
namespace ColoringRectangles.Row
open Layer Geometry Charge Window Totals
noncomputable section
open Classical
variable {α : Type} {L : List α} {P : α → Placed} {S T : Placed} {u : Nat}

def ratios : List Nat := [1,2,4,8]
def jpos (T : Placed) (u : Nat) := (2 + T.cell / (u:Int) - T.slot / (u:Int)).toNat
def offset (T : Placed) (u : Nat) (d : Bool) := if d then jpos T u else 4-jpos T u
def atRatio (T S : Placed) (u : Nat) (d a : Bool) :=
  S.size = u*T.size ∧ S.sign = d ∧ S.base = a ∧
  S.cell = T.cell / (u:Int) - dir d * (offset T u d : Int) ∧
  Cross d S.rect T.rect ∧ ¬Omitted d T.rect S.base S.mark

/-- A source already counted by the failed trigger at 2W. -/
def early (T S : Placed) (d : Bool) :=
  ∃ r : Nat, S.size = 2*r*T.size ∧
    (8 ≤ r ∨ (4 ≤ r ∧ S.base = false ∧ S.sign = d)) ∧
    S.slot ∈ bins (T.cell/2) d 0 r ∧ ∃ e, Retained d S.rect T.rect S.base S.mark e

def small (T S : Placed) (u : Nat) :=
  (jpos T u ≤ 3 ∧ atRatio T S u true true) ∨
  (u < 8 ∧ jpos T u ≤ 3 ∧ atRatio T S u true false) ∨
  (u < 8 ∧ atRatio T S u false false)

/-- Undo the shift of a slot that overlaps T. -/
theorem slotIndex (h : Overlap S T) (hw : 0 < T.size) (hu : 0 < u)
    (he : S.size = u*T.size) : S.slot = T.slot / (u:Int) := by
  obtain ⟨lo,hi⟩ := slotNested h he
  have hp : (0:Int) < T.size := by omega
  have hp' : (0:Int) < u := by omega
  have hh : S.start = (S.slot * (u:Int)) * T.size := by
    unfold Placed.start
    rw [he,Int.natCast_mul,Int.mul_assoc]
  have h₁ : S.slot * (u:Int) ≤ T.slot := by
    rw [hh] at lo
    exact Int.le_of_mul_le_mul_right lo hp
  have h₂ : T.slot < (S.slot + 1) * (u:Int) := by
    have lt : T.start < S.start + S.size := h.2
    have eq : S.start + S.size = ((S.slot+1)*(u:Int))*T.size := by
      rw [hh,he,Int.natCast_mul,Int.add_mul,Int.one_mul,Int.add_mul]
    rw [eq] at lt
    exact Int.lt_of_mul_lt_mul_right lt (Int.le_of_lt hp)
  have := (Int.le_ediv_iff_mul_le hp').mpr h₁
  have := Int.ediv_lt_of_lt_mul hp' h₂
  omega

theorem earlyLarge {r : Nat} {d e : Bool} (h : Overlap S T) (hw : 0 < T.size)
    (he : S.size = 2*r*T.size)
    (hr : 8 ≤ r ∨ (4 ≤ r ∧ S.base = false ∧ S.sign = d))
    (hit : Retained d S.rect T.rect S.base S.mark e) : early T S d := by
  refine ⟨r,he,hr,?_,e,hit⟩
  rw [slotIndex h hw (by omega) he, Int.natCast_mul, ← nested _ _ _ (by decide) (by omega)]
  apply inBins.mpr
  have hh : ∃ i : Int, -1 ≤ i ∧ i ≤ 4 ∧ T.slot / 2 = T.cell/2 - dir d * (0+i) := by
    cases d <;> cases heq : T.sign
    · exact ⟨-1,by decide,by decide,by simp [Placed.slot,dir,heq]; omega⟩
    · exact ⟨1,by decide,by decide,by simp [Placed.slot,dir,heq]; omega⟩
    · exact ⟨1,by decide,by decide,by simp [Placed.slot,dir,heq]; omega⟩
    · exact ⟨-1,by decide,by decide,by simp [Placed.slot,dir,heq]; omega⟩
  obtain ⟨i,l,v,eq⟩ := hh
  exact ⟨i,l,v,by rw [Int.natCast_zero]; exact congrArg (fun x : Int => x / (r:Int)) eq⟩

/-- For larger sources the crossing orientation is forced by the
sign of the shift and the order of the unshifted labels. -/
def Ordered (T S : Placed) (u : Nat) :=
  (Cross true S.rect T.rect → S.cell ≤ T.cell / (u:Int)) ∧
  (Cross false S.rect T.rect → T.cell / (u:Int) ≤ S.cell)

theorem between (T : Placed) (hu : u = 2 ∨ u = 4 ∨ u = 8) :
    -1 ≤ T.cell/(u:Int) - T.slot/(u:Int) ∧ T.cell/(u:Int) - T.slot/(u:Int) ≤ 1 := by
  unfold Placed.slot
  rcases hu with rfl|rfl|rfl <;> split <;> omega

theorem signed {d : Bool} (hs : S.slot = T.slot/(u:Int))
    (hu : u ∈ ratios) (cx : Cross d S.rect T.rect) (ho : Ordered T S u)
    (tie : u = 1 → d = S.sign ∧ (S.sign = true → T.sign = true)) :
    S.sign = d ∧ (d = true → jpos T u ≤ 3) ∧
    S.cell = T.cell/(u:Int) - dir d * (offset T u d : Int) := by
  simp [ratios] at hu
  rcases hu with rfl | hu
  · obtain ⟨rfl,ht⟩ := tie rfl
    cases hs' : S.sign <;> cases ht' : T.sign <;>
      simp [jpos,offset,dir,Placed.slot,hs',ht'] at hs ht ⊢ <;> omega
  · have hb := between T hu
    have hdir : S.sign = d := by
      unfold Placed.slot at hs
      unfold Ordered at ho
      cases d <;> cases e : S.sign <;> try rfl
      · have ord := ho.2 cx
        rw [e] at hs
        simp at hs
        unfold Placed.slot at hb
        omega
      · have ord := ho.1 cx
        rw [e] at hs
        simp at hs
        unfold Placed.slot at hb
        omega
    refine ⟨hdir,?_,?_⟩
    · unfold jpos; omega
    · rw [show S.slot = S.cell + (if S.sign then 2 else -2) from rfl, hdir] at hs
      cases d <;> simp [jpos,offset,dir] at hs ⊢ <;> omega

def Dyadic (s : Placed) := ∃ a : Nat, s.size = 2^a

theorem dyadicRatio (ht : Dyadic T) (hs : Dyadic S) (h : T.size ≤ S.size) :
    (∃ u ∈ ratios, S.size = u*T.size) ∨ (∃ r, 8 ≤ r ∧ S.size = 2*r*T.size) := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hs
  rw [ha,hb] at h
  have ab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have e : S.size = 2^(b-a)*T.size := by rw [ha,hb,← Nat.pow_add,Nat.sub_add_cancel ab]
  generalize b-a = n at e
  by_cases hn : n < 4
  · refine Or.inl ⟨2^n,?_,e⟩
    have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h' with rfl|rfl|rfl|rfl <;> decide
  · refine Or.inr ⟨2^(n-1),?_,?_⟩
    · change 2^3 ≤ 2^(n-1)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [e,← Nat.pow_succ', show (n-1).succ = n by omega]

theorem orderedOfLabels {s t : Nat} (hs : S.labelled s) (ht : T.labelled t)
    (he : S.size = u*T.size)
    (fwd : Cross true S.rect T.rect → s < t)
    (bwd : Cross true T.rect S.rect → t < s) : Ordered T S u := by
  have hp := hs.1
  have div : ∀ a b : Nat, a < b → a/S.size ≤ b/S.size := by
    intro a b h
    exact (Nat.le_div_iff_mul_le hp).mpr
      (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_lt h))
  have step : T.cell / (u:Int) = ((t/S.size : Nat) : Int) := by
    rw [ht.2,← Int.natCast_ediv,Nat.div_div_eq_div_mul,he,Nat.mul_comm u]
  unfold Ordered
  rw [step,hs.2]
  exact ⟨fun h => Int.ofNat_le.mpr (div s t (fwd h)),
    fun h => Int.ofNat_le.mpr (div t s (bwd (crossReverse h)))⟩

theorem classify (h : Overlap S T) (hw : 0 < T.size) (ht : Dyadic T) (hs : Dyadic S)
    (ho : ∀ v ∈ ratios, S.size = v*T.size → Ordered T S v)
    (hit : eligible T S) :
    early T S true ∨ early T S false ∨ ∃ u ∈ ratios, small T S u := by
  obtain ⟨d,e,ha,hl,hu⟩ := hit
  have le : T.size ≤ S.size := by rcases hl with h|h <;> omega
  rcases dyadicRatio ht hs le with ⟨u,um,eq⟩ | ⟨r,hr,he⟩
  · have rng : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 8 := by simpa [ratios] using um
    have lt : S.size < 16*T.size := by
      rcases rng with rfl|rfl|rfl|rfl <;> omega
    have cx := hu.resolve_left (Nat.not_le.mpr lt)
    have ord := ho u um eq
    have tie : u = 1 → d = S.sign ∧ (S.sign = true → T.sign = true) := by
      intro he
      subst u
      exact (hl.resolve_left (by omega)).2
    have huv : 0 < u := by omega
    obtain ⟨hd,hj,hc⟩ := signed (slotIndex h hw huv eq) um cx ord tie
    have hit' : atRatio T S u d S.base := ⟨eq,hd,rfl,hc,cx,ha.2⟩
    cases hb : S.base with
    | true =>
      have e' : d = true := hd.symm.trans (S.positiveBase hb)
      rw [e',hb] at hit'
      exact Or.inr (.inr ⟨u,um,.inl ⟨hj e',hit'⟩⟩)
    | false =>
      rw [hb] at hit'
      by_cases h8 : u = 8
      · subst u
        have early' := earlyLarge (r:=4) h hw eq (.inr ⟨by decide,hb,hd⟩) ha
        cases d
        · exact Or.inr (.inl early')
        · exact Or.inl early'
      · refine Or.inr (.inr ⟨u,um,.inr ?_⟩)
        cases d
        · exact Or.inr ⟨by omega,hit'⟩
        · exact Or.inl ⟨by omega,hj rfl,hit'⟩
  · have early' := earlyLarge h hw he (.inl hr) ha
    cases d
    · exact Or.inr (.inl early')
    · exact Or.inl early'

def promoteds (L : List α) (P : α → Placed) (T : Placed) (u : Nat) (d : Bool) :=
  (select L (fun i => atRatio T (P i) u d false)).map (fun i => (P i).rect)

def TreeAt (L : List α) (P : α → Placed) (T : Placed) (u : Nat) (d : Bool) :=
  Promotion.Tree T.rect d (T.cell/(u:Int)) (u*T.size) (offset T u d) (decide (u > 1))
    (promoteds L P T u d)

/-- A local row input only uses the signed overlap arithmetic, base
witness caps, the failed test at 2W, and promotion trees on the exact
sublists of proper promoted sources. -/
structure Inputs (L : List α) (P : α → Placed) (T : Placed) : Prop where
  size : 0 < T.size
  scale : Dyadic T
  scales : ∀ i ∈ L, Dyadic (P i)
  overlap : ∀ i ∈ L, Overlap (P i) T
  order : ∀ i ∈ L, ∀ u ∈ ratios, (P i).size = u*T.size → Ordered T (P i) u
  failed : ∀ d, count L (fun i => early T (P i) d) ≤ 2*theta d*T.size
  bases : ∀ u ∈ ratios, jpos T u ≤ 3 →
    count L (fun i => atRatio T (P i) u true true) ≤ 2*u*(jpos T u + 1)*T.size
  trees : ∀ u ∈ ratios, u < 8 → ∀ d, (d = true → jpos T u ≤ 3) → TreeAt L P T u d

def otherDen (d : Bool) := if d then den false 2 else den true 2

theorem promotedCost {d : Bool} (h : TreeAt L P T u d) :
    count L (fun i => atRatio T (P i) u d false) * D ≤
      g d (offset T u d) * u *
      betaNum 2 (T.cell/(u:Int)) d (offset T u d) (decide (u > 1)) * otherDen d * T.size := by
  have hh := Promotion.twoRefinements h
  unfold promoteds at hh
  rw [List.length_map,← count_eq] at hh
  have hd : D = den d 2 * otherDen d := by
    cases d
    · exact Nat.mul_comm _ _
    · rfl
  rw [hd]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_right (otherDen d) hh)
    (Nat.le_of_eq ?_)) <;> ac_rfl

theorem splitSmall (L : List α) (P : α → Placed) (T : Placed) (u : Nat) :
    count L (fun i => small T (P i) u) ≤
      (if jpos T u ≤ 3 then count L (fun i => atRatio T (P i) u true true) else 0) +
      (if u < 8 ∧ jpos T u ≤ 3 then count L (fun i => atRatio T (P i) u true false) else 0) +
      (if u < 8 then count L (fun i => atRatio T (P i) u false false) else 0) := by
  have plus (p q r : α → Prop) :
      count L (fun i => p i ∨ q i ∨ r i) ≤ count L p + count L q + count L r := by
    unfold count
    rw [← total_add,← total_add]
    refine total_mono fun i _ => ?_
    by_cases h : p i ∨ q i ∨ r i
    · rw [pos h]
      rcases h with a|a|a <;> rw [pos a] <;> omega
    · rw [neg h]; exact Nat.zero_le _
  have gate (p : Prop) (r : α → Prop) [Decidable p] :
      count L (fun i => p ∧ r i) = if p then count L r else 0 := by
    by_cases h : p <;> simp [h,count,ind,total_const]
  simp only [small,← and_assoc]
  refine Nat.le_trans (plus _ _ _) ?_
  rw [gate, gate, gate]
  exact Nat.le_refl _

theorem smallCost (h : Inputs L P T) (hu : u ∈ ratios) :
    count L (fun i => small T (P i) u) * D ≤ proper T.cell T.slot u * T.size := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (splitSmall L P T u)) ?_
  rw [Nat.add_mul,Nat.add_mul]
  unfold proper
  dsimp only
  rw [show (2 + T.cell/(u:Int) - T.slot/(u:Int)).toNat = jpos T u from rfl]
  rw [Nat.add_mul (_ + _) _ T.size, Nat.add_mul _ _ T.size]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · by_cases hj : jpos T u ≤ 3
    · rw [if_pos hj,if_pos hj]
      exact Nat.le_trans (Nat.mul_le_mul_right D (h.bases u hu hj)) (Nat.le_of_eq (by ac_rfl))
    · rw [if_neg hj,if_neg hj,Nat.zero_mul,Nat.zero_mul]
      exact Nat.le_refl _
  · by_cases hp : u < 8 ∧ jpos T u ≤ 3
    · rw [if_pos hp,if_pos hp]
      have hh := promotedCost (h.trees u hu hp.1 true (fun _ => hp.2))
      simp only [g,if_true,offset,otherDen] at hh
      exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))
    · rw [if_neg hp,if_neg hp,Nat.zero_mul,Nat.zero_mul]
      exact Nat.le_refl _
  · by_cases hn : u < 8
    · rw [if_pos hn,if_pos hn]
      exact promotedCost (h.trees u hu hn false (by simp))
    · rw [if_neg hn,if_neg hn,Nat.zero_mul,Nat.zero_mul]
      exact Nat.le_refl _

def tailCost (T : Placed) : Nat :=
  2 * (theta true + theta false) * D + total ratios (proper T.cell T.slot)

theorem retained (h : Inputs L P T) :
    count L (fun i => eligible T (P i)) * D ≤ tailCost T * T.size := by
  have hh : count L (fun i => eligible T (P i)) ≤
      count L (fun i => early T (P i) true) + count L (fun i => early T (P i) false) +
      total ratios (fun u => count L (fun i => small T (P i) u)) := by
    unfold count
    rw [swap ratios L (fun u i => ind (small T (P i) u)),← total_add,← total_add]
    refine total_mono fun i hi => ?_
    by_cases he : eligible T (P i)
    · rw [pos he]
      rcases classify (h.overlap i hi) h.size h.scale (h.scales i hi) (h.order i hi) he
        with e|e|⟨u,hu,e⟩
      · rw [pos e]; omega
      · rw [pos e]; omega
      · have hv := atMost hu (fun v => ind (small T (P i) v))
        rw [pos e] at hv
        omega
    · rw [neg he]; exact Nat.zero_le _
  refine Nat.le_trans (Nat.mul_le_mul_right D hh) ?_
  unfold tailCost
  rw [Nat.add_mul,Nat.add_mul _ _ T.size]
  apply Nat.add_le_add
  · refine Nat.le_trans (Nat.mul_le_mul_right D (Nat.add_le_add (h.failed true) (h.failed false))) ?_
    rw [← Nat.add_mul,← Nat.mul_add]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [Nat.mul_comm (total ratios _), Nat.mul_comm (total ratios _),← total_mul,← total_mul]
    refine total_mono fun u hu => ?_
    rw [Nat.mul_comm, Nat.mul_comm T.size]
    exact smallCost h hu

theorem recombine (q : Nat) (hq : T.cell = q) :
    cornerMark (T.cell + 2*dir T.sign) T.sign + tailCost T = scaled q T.sign := by
  have e : T.slot = T.cell + 2*dir T.sign := by
    unfold Placed.slot
    cases T.sign <;> simp [dir]
  unfold tailCost
  rw [e,hq,← Nat.add_assoc]
  rfl

/-- The half-edge allowance, using only the geometric corner/mark budget
as a separate input. The next module discharges this input. -/
theorem allowance (h : Inputs L P T) (q : Nat) (hq : T.cell = q)
    (hcm : total L (fun i => cornerPart T (P i) + markPart T (P i)) * D ≤
     2 * cornerMark (T.cell + 2 * dir T.sign) T.sign * T.size) :
    5 * total L (fun i => halfCost T (P i)) ≤ 36986 * T.size := by
  have whole : total L (fun i => halfCost T (P i)) * D ≤ 2 * scaled q T.sign * T.size := by
    unfold halfCost
    rw [total_add,total_mul,Nat.add_mul,← recombine q hq,Nat.mul_add,Nat.add_mul]
    refine Nat.add_le_add hcm ?_
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 (retained h)
  have lt := unrestricted q T.sign
  have hd : D > 0 := by rw [denominators.2.2.1]; decide
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left 5 whole) ?_
  calc
    _ = 2 * (5*scaled q T.sign) * T.size := by ac_rfl
    _ ≤ 2 * (18493*D) * T.size :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))
    _ = 36986 * T.size * D := by
      rw [← Nat.mul_assoc,show 2*18493 = 36986 by decide]
      ac_rfl

end
end ColoringRectangles.Row
