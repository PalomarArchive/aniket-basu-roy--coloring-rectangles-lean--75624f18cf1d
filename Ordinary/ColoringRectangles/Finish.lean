module

public import ColoringRectangles.Traversal

@[expose] public section

/-!
# Translating a completed traversal into a round

The allocation uses slots 2 through w+1. The coloring uses 0 through w-1.
Both windows and assigned slots must be shifted, including the windows of
delayed rectangles when counting their enclosing neighbors.
-/
namespace ColoringRectangles.Traversal
open Geometry Ordinary
variable {α : Type} {P : α → Placed} {l : List α} {w : Nat}

def slide (J : Window) : Window := ⟨J.start-2,J.size,J.pos⟩

theorem slideHas {J : Window} (pos : 2 ≤ J.start) (s : Nat) :
    (slide J).has s ↔ J.has (s+2) := by
  simp only [Window.has,slide]
  omega

theorem slideInside {J K : Window} (pj : 2 ≤ J.start) (pk : 2 ≤ K.start) :
    (slide J).inside (slide K) ↔ J.inside K := by
  constructor
  · intro h s hs
    have eq : s-2+2 = s := by have := hs.1; omega
    have ht := (slideHas pj (s-2)).mpr (eq.symm ▸ hs)
    have hk := (slideHas pk (s-2)).mp (h _ ht)
    rwa [eq] at hk
  · intro h s hs
    exact (slideHas pk s).mpr (h _ ((slideHas pj s).mp hs))

def chosen (f : α → Option Nat) (i : α) : Nat := (f i).getD 0 - 2

theorem finish_round (a : Data P l w) (u : Window) (f : α → Option Nat)
    (h : Fits a u [] l f) : Nonempty (Ordinary.Round (fun i => (P i).rect) l w) := by
  have lo := fun i hi => (a.palette i hi).1
  have assigned : ∀ i ∈ l, f i ≠ none →
      f i = some (chosen f i + 2) ∧ chosen f i < w := by
    intro i hi n
    cases eq : f i with
    | none => contradiction
    | some s =>
      have b := a.palette i hi
      have x := (h.slots _ _ eq).2
      unfold Window.has at x
      simp only [chosen,eq,Option.getD_some,Option.some.injEq]
      omega
  refine ⟨⟨fun i => slide (a.I i),fun i => f i = none,chosen f,?_,?_,?_,
    fun i hi n => (assigned i hi n).2,?_⟩⟩
  · intro i hi j hj e s x y
    apply (slideInside (lo i hi) (lo j hj)).mpr
    exact lam a i hi j hj e (s+2) ((slideHas (lo i hi) s).mp x)
      ((slideHas (lo j hj) s).mp y)
  · intro i hi _ x y p
    refine Nat.le_trans (count_mono ?_) (a.density i hi x y p)
    intro j hj q
    exact ⟨q.1,(slideInside (lo j hj) (lo i hi)).mp q.2⟩
  · intro i hi delayed
    refine Nat.le_trans (h.supp i hi delayed) (Nat.mul_le_mul_left 10 (count_mono ?_))
    rintro j hj ⟨encl,s,eq,inside⟩
    have n : f j ≠ none := by simp [eq]
    refine ⟨n,encl,(slideHas (lo i hi) _).mpr ?_⟩
    have v := Option.some.inj (eq.symm.trans (assigned j hj n).1)
    rwa [← v]
  · intro s t sub ne hs
    apply h.leaf (s+2) t sub ne
    intro i hi
    have eq := (assigned i (sub.subset hi) (hs i hi).1).1
    rwa [(hs i hi).2] at eq

/-- The complete allocation round, including the delay and leaf conditions. -/
theorem round (a : Data P l w) : Nonempty (Ordinary.Round (fun i => (P i).rect) l w) := by
  obtain ⟨u,f,h⟩ := solve a
  exact finish_round a u f h

end ColoringRectangles.Traversal
