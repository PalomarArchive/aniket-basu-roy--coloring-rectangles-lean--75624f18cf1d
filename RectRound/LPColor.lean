module

public import RectRound.Phase
public import RectRound.Minimal

@[expose] public section

/-!
# A palette of mass eight for every feasible point of the linear program

In a crossing-free family, every meeting pair has at least two corner
incidences counting multiplicity. The sum of the four point loads at a
rectangle's corners is at most eight. We keep the diagonal in the count,
so that the resulting neighborhood bound includes the owner's own rate.
-/
open Finset ColoringRectangles.Compression
open scoped Classical
namespace RectRound.LP
open PhaseBits

variable {α : Type} [LinearOrder α] {n : ℕ}

private def endpoints (l r a b : α) : ℚ :=
  (if a ≤ l ∧ l ≤ b then 1 else 0) + (if a ≤ r ∧ r ≤ b then 1 else 0)

private theorem endpoints_nn (l r a b : α) : 0 ≤ endpoints l r a b := by
  unfold endpoints
  split <;> split <;> norm_num

private theorem endpoints_one {l r a b x : α} (hx : l ≤ x ∧ x ≤ r)
    (hx' : a ≤ x ∧ x ≤ b) (h : ¬ (l < a ∧ b < r)) :
    1 ≤ endpoints l r a b := by
  unfold endpoints
  rcases le_or_gt a l with e|e
  · rw [if_pos (And.intro e (hx.1.trans hx'.2))]
    split <;> norm_num
  · have f : r ≤ b := le_of_not_gt fun g => h ⟨e,g⟩
    rw [if_pos (And.intro (hx'.1.trans hx.2) f)]
    split <;> norm_num

private theorem endpoints_two {l r a b : α} (ok : l ≤ r) (h : a < l ∧ r < b) :
    endpoints l r a b = 2 := by
  unfold endpoints
  rw [if_pos (And.intro h.1.le (ok.trans h.2.le)),
      if_pos (And.intro (h.1.le.trans ok) h.2.le)]
  norm_num

private def corners (A B : Rect α) : ℚ :=
  endpoints A.left A.right B.left B.right * endpoints A.bottom A.top B.bottom B.top

private theorem corners_nn (A B : Rect α) : 0 ≤ corners A B :=
  mul_nonneg (endpoints_nn _ _ _ _) (endpoints_nn _ _ _ _)

private theorem corners_one {A B : Rect α} {x y : α}
    (a : A.atPoint x y) (b : B.atPoint x y)
    (hx : ¬ (A.left < B.left ∧ B.right < A.right))
    (hy : ¬ (A.bottom < B.bottom ∧ B.top < A.top)) :
    1 ≤ corners A B :=
  one_le_mul_of_one_le_of_one_le (endpoints_one a.1 b.1 hx) (endpoints_one a.2 b.2 hy)

variable {R : Fin n → Rect α} {U : Vertices n} {w : Fin n → ℚ} {i j : Fin n}

private theorem two_inside {x y : α} (a : (R i).atPoint x y) (b : (R j).atPoint x y)
    (hij : ¬ Cross R i j) (hji : ¬ Cross R j i)
    (nested : ((R i).left < (R j).left ∧ (R j).right < (R i).right) ∨
              ((R i).bottom < (R j).bottom ∧ (R j).top < (R i).top)) :
    2 ≤ corners (R j) (R i) := by
  unfold corners
  rcases nested with hx|hy
  · have v : ¬ ((R j).bottom < (R i).bottom ∧ (R i).top < (R j).top) :=
      fun e => hji ⟨hx.1,hx.2,e⟩
    rw [endpoints_two (R j).widthOK hx]
    linarith only [endpoints_one b.2 a.2 v]
  · have u : ¬ ((R j).left < (R i).left ∧ (R i).right < (R j).right) :=
      fun e => hij ⟨e.1,e.2,hy⟩
    rw [endpoints_two (R j).heightOK hy]
    linarith only [endpoints_one b.1 a.1 u]

private theorem corners_pair (hij : ¬ Cross R i j) (hji : ¬ Cross R j i) :
    2 * (if (R i).meets (R j) then (1 : ℚ) else 0) ≤
      corners (R i) (R j) + corners (R j) (R i) := by
  by_cases h : (R i).meets (R j)
  · rw [if_pos h,mul_one]
    obtain ⟨x,y,a,b⟩ := h
    by_cases f : ((R i).left < (R j).left ∧ (R j).right < (R i).right) ∨
                ((R i).bottom < (R j).bottom ∧ (R j).top < (R i).top)
    · exact (two_inside a b hij hji f).trans (le_add_of_nonneg_left (corners_nn _ _))
    by_cases g : ((R j).left < (R i).left ∧ (R i).right < (R j).right) ∨
                ((R j).bottom < (R i).bottom ∧ (R i).top < (R j).top)
    · exact (two_inside b a hji hij g).trans (le_add_of_nonneg_right (corners_nn _ _))
    have h₁ := corners_one a b (not_or.mp f).1 (not_or.mp f).2
    have h₂ := corners_one b a (not_or.mp g).1 (not_or.mp g).2
    linarith only [h₁,h₂]
  · rw [if_neg h,mul_zero]
    exact add_nonneg (corners_nn _ _) (corners_nn _ _)

private theorem flags (A : Rect α) (x y : α) :
    (if A.left ≤ x ∧ x ≤ A.right then (1 : ℚ) else 0) *
      (if A.bottom ≤ y ∧ y ≤ A.top then 1 else 0) =
      (if A.atPoint x y then 1 else 0) := by
  by_cases h : A.left ≤ x ∧ x ≤ A.right <;> simp [h,Rect.atPoint]

private theorem budget (h : Feasible R U w) (V : Vertices n) (i : Fin n) :
    (∑ j ∈ V, corners (R i) (R j) * w j) ≤ 8 := by
  simp only [corners,endpoints,add_mul,mul_add,flags]
  simp only [ite_mul,one_mul,zero_mul,sum_add_distrib]
  have point := h.hpoint V
  linarith only [point (R i).left (R i).bottom, point (R i).left (R i).top,
    point (R i).right (R i).bottom, point (R i).right (R i).top]

/-- The closed-neighborhood bound holds in every nonempty induced
subfamily of the positive support of any feasible LP solution. -/
theorem Feasible.light (h : Feasible R U w) {V : Vertices n}
    (ne : V.Nonempty) (pos : ∀ i ∈ V, 0 < w i) :
    ∃ i ∈ V, (∑ j ∈ V, if (R i).meets (R j) then w j else 0) ≤ 8 := by
  have free (i : Fin n) (hi : i ∈ V) (j : Fin n) (hj : j ∈ V) : ¬Cross R i j :=
    minimal_free R U i (h.supp i (pos i hi)) j (h.supp j (pos j hj))
  exact Rate.light_of_charges (fun i j => corners (R i) (R j)) h.nn ne pos
    (fun i _ => budget h V i)
    (fun i hi j hj => corners_pair (free i hi j hj) (free j hj i hi))

/-- The actual rational atoms and independent sets of one LP phase,
together with their correctness and denominator certificates. -/
structure Palette (R : Fin n → Rect α) (w : Fin n → ℚ) (D : ℕ) where
  d : ℕ
  S : Fin d → Vertices n
  a : Fin d → ℚ
  num : d ≤ n+1
  ind : ∀ k, Indep (points R) (S k)
  nn : ∀ k, 0 ≤ a k
  ag : ∀ k, Grid D (a k)
  tot : (∑ k, a k) = 8
  svc : ∀ v, (∑ k, if v ∈ S k then a k else 0) = w v

/-- Compute the palette from the rational rates and endpoint comparisons.
The feasibility and common-denominator witnesses are erased at runtime. -/
def Feasible.compute {D : ℕ} (h : Feasible R U w) (grid : ∀ i, Grid D (w i)) :
    Palette R w D := by
  let B := univ.filter fun i => 0 < w i
  have pos (i : Fin n) (hi : i ∈ B) := (mem_filter.mp hi).2
  have supp (i : Fin n) (hp : 0 < w i) : i ∈ B := mem_filter.mpr ⟨mem_univ i,hp⟩
  have light : Rate.HasLight R w B 8 :=
    fun _ sub ne => h.light ne (fun i hi => pos i (sub hi))
  let P := Rate.computePalette (by norm_num) light pos (Finset.Subset.refl B)
  have num : B.card ≤ n := by simpa using card_le_univ B
  exact ⟨P.d,P.S,P.a,P.num.trans (Nat.add_le_add_right num 1),P.ind,P.an,
    P.grid D ⟨D*8,by simp⟩ grid,P.tot,P.svc h.nn supp⟩

/-- The LP may return any feasible rates. At most n+1 terms suffice for
an exact weighted coloring, with no restriction on the denominators. -/
theorem Feasible.common_palette (h : Feasible R U w) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ n + 1 ∧ (∀ k, Indep (points R) (S k)) ∧ (∀ k, 0 ≤ a k) ∧
      (∀ D, (∀ i, Grid D (w i)) → ∀ k, Grid D (a k)) ∧ (∑ k, a k) = 8 ∧
      (∀ v, (∑ k, if v ∈ S k then a k else 0) = w v) := by
  let B := univ.filter fun i => 0 < w i
  have pos (i : Fin n) (hi : i ∈ B) := (mem_filter.mp hi).2
  have supp (i : Fin n) (hp : 0 < w i) : i ∈ B := mem_filter.mpr ⟨mem_univ i,hp⟩
  obtain ⟨d,S,a,num,_,sep,an,ag,tot,cov⟩ :=
    Rate.paletteColor_grid (R := R) (c := 8) (by norm_num) h.nn (subset_univ B) pos supp
      (fun _ sub ne => h.light ne (fun i hi => pos i (sub hi)))
  refine ⟨d,S,a,by simpa using num,sep,an,?_,tot,cov⟩
  intro D grid
  exact ag D ⟨D*8,by simp⟩ grid

theorem Feasible.colored_grid {D : ℕ} (h : Feasible R U w)
    (grid : ∀ i, Grid D (w i)) :
    ∃ (d : ℕ) (S : Fin d → Vertices n) (a : Fin d → ℚ),
      d ≤ n + 1 ∧ (∀ k, Indep (points R) (S k)) ∧ (∀ k, 0 ≤ a k) ∧
      (∀ k, Grid D (a k)) ∧ (∑ k, a k) = 8 ∧
      (∀ v, (∑ k, if v ∈ S k then a k else 0) = w v) := by
  let P := h.compute grid
  exact ⟨P.d,P.S,P.a,P.num,P.ind,P.nn,P.ag,P.tot,P.svc⟩

/-- Forget the common-denominator guarantee. -/
theorem Feasible.colored (h : Feasible R U w) : Phase.Colored R 8 w := by
  obtain ⟨d,S,a,num,sep,an,_,tot,cov⟩ := h.common_palette
  exact ⟨d,S,a,num,sep,an,tot,cov⟩

theorem oracle (R : Fin n → Rect α) (h : ∀ U, ∃ w, Feasible R U w) : Phase.Oracle R 8 := by
  intro U
  obtain ⟨w,hw⟩ := h U
  exact ⟨w,hw.nn,fun i hp => minimal_sub R U (hw.supp i hp),hw.cover,hw.colored⟩

end RectRound.LP
