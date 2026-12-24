module

public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Finite ordered test positions

The ranks here are in the current live set. They change when a position is
deleted. Two live positions with consecutive ranks remain consecutive under
any deletion preserving both.
-/
namespace RectRound.Grundy
open Finset

variable {α : Type} [LinearOrder α] {S T U : Finset α} {x y z : α}

def rank (T : Finset α) (x : α) : ℕ := (T.filter (· < x)).card

def gap (T : Finset α) (x y : α) : ℕ :=
  rank T x - rank T y + (rank T y - rank T x)

theorem rank_lt (hx : x ∈ T) (h : x < y) : rank T x < rank T y := by
  have sub : T.filter (· < x) ⊆ T.filter (· < y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 h⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x, mem_filter.mpr ⟨hx, h⟩, fun he => lt_irrefl _ (mem_filter.mp he).2⟩)

theorem rank_inj (hx : x ∈ T) (hy : y ∈ T) (eq : rank T x = rank T y) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((rank_lt hx h).ne eq).elim
  · exact h
  · exact ((rank_lt hy h).ne eq.symm).elim

theorem gap_le (sub : T ⊆ S) (x y : α) : gap T x y ≤ S.card := by
  have hx : rank T x ≤ T.card := card_filter_le _ _
  have hy : rank T y ≤ T.card := card_filter_le _ _
  have ht := card_le_card sub
  unfold gap
  omega

theorem consecutive (hx : x ∈ T) (h : x < y)
    (none : ∀ z ∈ T, x < z → z < y → False) : rank T x + 1 = rank T y := by
  have eq : T.filter (· < y) = insert x (T.filter (· < x)) := by
    ext z
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hz, hzy⟩
      rcases lt_trichotomy z x with h'|h'|h'
      · exact Or.inr ⟨hz,h'⟩
      · exact Or.inl h'
      · exact (none z hz h' hzy).elim
    · rintro (rfl|⟨hz,hzx⟩)
      · exact ⟨hx,h⟩
      · exact ⟨hz,lt_trans hzx h⟩
  unfold rank
  rw [eq, card_insert_of_notMem (by simp)]

theorem consecutive_sub (sub : U ⊆ T) (hx : x ∈ U) (hy : y ∈ U)
    (h : rank T x + 1 = rank T y) : rank U x + 1 = rank U y := by
  have xy : x < y := by
    rcases lt_trichotomy x y with he|he|he
    · exact he
    · rw [he] at h; omega
    · have := rank_lt (sub hy) he; omega
  apply consecutive hx xy
  intro z hz hxz hzy
  have := rank_lt (sub hx) hxz
  have := rank_lt (sub hz) hzy
  omega

/-- Each distinct live target can be approached by a move to one neighbor. -/
theorem toward (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    ∃ z ∈ T, (rank T z + 1 = rank T x ∨ rank T x + 1 = rank T z) ∧
      gap T z y + 1 = gap T x y := by
  rcases lt_or_gt_of_ne hne with h|h
  · let F := T.filter (x < ·)
    have hn : F.Nonempty := ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
    have hz := mem_filter.mp (F.min'_mem hn)
    have cr : rank T x + 1 = rank T (F.min' hn) := by
      apply consecutive hx hz.2
      intro t ht hxt htz
      exact not_lt.mpr (F.min'_le t (mem_filter.mpr ⟨ht,hxt⟩)) htz
    refine ⟨_, hz.1, Or.inr cr, ?_⟩
    have hh := rank_lt hx h
    unfold gap
    omega
  · let F := T.filter (· < x)
    have hn : F.Nonempty := ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
    have hz := mem_filter.mp (F.max'_mem hn)
    have cr : rank T (F.max' hn) + 1 = rank T x := by
      apply consecutive hz.1 hz.2
      intro t ht hzt htx
      exact not_lt.mpr (F.le_max' t (mem_filter.mpr ⟨ht,htx⟩)) hzt
    refine ⟨_, hz.1, Or.inl cr, ?_⟩
    have hh := rank_lt hy h
    unfold gap
    omega

/-- At a cut just before y the extremal live positions on either side
are consecutive, whenever they are both present. -/
def Brackets (T : Finset α) (y x : α) : Prop :=
  (∀ t ∈ T, t < y → t ≤ x) ∧ (∀ t ∈ T, y ≤ t → x ≤ t)

theorem near_cut (hx : x ∈ T) (y : α) :
    ∃ z ∈ T, min y x ≤ z ∧ z ≤ max y x ∧ Brackets T y z := by
  rcases lt_or_ge x y with h|h
  · let F := T.filter (· < y)
    have hn : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hz := mem_filter.mp (F.max'_mem hn)
    refine ⟨_, hz.1, (min_le_right _ _).trans (F.le_max' x (mem_filter.mpr ⟨hx,h⟩)),
      hz.2.le.trans (le_max_left _ _), ?_, ?_⟩
    · exact fun t ht ht' => F.le_max' t (mem_filter.mpr ⟨ht,ht'⟩)
    · exact fun _ _ ht' => hz.2.le.trans ht'
  · let F := T.filter (y ≤ ·)
    have hn : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    have hz := mem_filter.mp (F.min'_mem hn)
    refine ⟨_, hz.1, (min_le_left _ _).trans hz.2,
      (F.min'_le x (mem_filter.mpr ⟨hx,h⟩)).trans (le_max_right _ _), ?_, ?_⟩
    · exact fun _ _ ht' => ht'.le.trans hz.2
    · exact fun t ht ht' => F.min'_le t (mem_filter.mpr ⟨ht,ht'⟩)

theorem gap_cut (hx : x ∈ T) (hz : z ∈ T) (bx : Brackets T y x)
    (bz : Brackets T y z) : gap T x z ≤ 1 := by
  have aux : ∀ {a b : α}, a ∈ T → Brackets T y a → Brackets T y b →
      a < b → rank T a + 1 = rank T b := by
    intro a b ha ba bb hab
    apply consecutive ha hab
    intro t ht hat htb
    rcases lt_or_ge t y with lt|ge
    · exact not_le_of_gt hat (ba.1 t ht lt)
    · exact not_le_of_gt htb (bb.2 t ht ge)
  unfold gap
  rcases lt_trichotomy x z with h|h|h
  · have := aux hx bx bz h; omega
  · rw [h]; omega
  · have := aux hz bz bx h; omega

/-- A whole block of a color, represented on the original ordered set S. -/
def Block (S : Finset α) (P : α → Prop) (x y : α) : Prop :=
  ∀ t ∈ S, min x y ≤ t → t ≤ max x y → P t

variable {P : α → Prop}

theorem Block.join (h : Block S P x y) (g : Block S P y z) : Block S P x z := by
  intro t ht lo hi
  rcases le_total t y with l|r
  · rcases min_le_iff.mp lo with l'|r'
    · exact h t ht ((min_le_left _ _).trans l') (l.trans (le_max_right _ _))
    · exact g t ht ((min_le_right _ _).trans r') (l.trans (le_max_left _ _))
  · rcases le_max_iff.mp hi with l'|r'
    · exact h t ht ((min_le_right _ _).trans r) (l'.trans (le_max_left _ _))
    · exact g t ht ((min_le_left _ _).trans r) (r'.trans (le_max_right _ _))

theorem Block.shorten (h : Block S P x y) (lo : min x y ≤ z)
    (hi : z ≤ max x y) : Block S P x z := by
  intro t ht lt gt
  exact h t ht ((le_min (min_le_left _ _) lo).trans lt)
    (gt.trans (max_le (le_max_left _ _) hi))

end RectRound.Grundy
