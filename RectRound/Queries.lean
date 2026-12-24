module

public import RectRound.Driver

@[expose] public section

/-!
# Number and dimensions of the LP requests

This records the branch-by-branch trace of the executable loop, including
the first rejected answer if there is one. The proof counts generated
systems and their actual rows, independently of any timing assumption.
-/
namespace RectRound.LP
open Finset ColoringRectangles.Compression
variable {n : ℕ} {α : Type} [LinearOrder α] (R : Fin n → Rect α) (solve : Solver n)

def requests : ℕ → (z : Fin n → ℚ) → (∀ i, 0 ≤ z i) → List (Finset (Vertex.Row n))
  | 0, _, _ => []
  | k+1, z, zn =>
    if ne : (live z).Nonempty then
      let rows := Vertex.rows R (live z)
      let a := solve rows
      rows :: (if ok : a.OK rows then
        let b := makeBatch R z zn ne a ok
        requests k b.step.next (fun i => sub_nonneg.mpr (b.step.served i))
      else [])
    else []

def calls := requests R solve n (fun _ => 1) (fun _ => zero_le_one)

theorem request_bounds (k : ℕ) (z : Fin n → ℚ) (zn : ∀ i, 0 ≤ z i) :
    (requests R solve k z zn).length ≤ k ∧
    (∀ F ∈ requests R solve k z zn, F.card ≤ 2*n*n + 4*n) ∧
    ∀ l, loop (makeBatch R) solve k z zn = some l →
      (requests R solve k z zn).length = l.length := by
  induction k generalizing z with
  | zero =>
    simp only [requests,loop]
    split <;> simp
  | succ k ih =>
    rw [requests,loop]
    split
    · rename_i ne
      dsimp only
      split
      · rename_i ok
        let b := makeBatch R z zn ne _ ok
        obtain ⟨le,bd,same⟩ := ih b.step.next (fun i => sub_nonneg.mpr (b.step.served i))
        refine ⟨Nat.succ_le_succ le,?_,?_⟩
        · intro F hf
          rcases List.mem_cons.mp hf with rfl|h
          · exact matrix_size R _
          · exact bd F h
        · intro l hl
          obtain ⟨l',eq,rfl⟩ := Option.map_eq_some_iff.mp hl
          exact congrArg Nat.succ (same _ eq)
      · simpa using matrix_size R (live z)
    · simp

theorem query_size :
    (calls R solve).length ≤ n ∧
    (∀ F ∈ calls R solve, F.card ≤ 2*n*n + 4*n) ∧
    ((calls R solve).map Finset.card).sum ≤ n * (2*n*n + 4*n) ∧
    ∀ l, run R solve = some l → (calls R solve).length = l.length := by
  obtain ⟨le,bd,eq⟩ := request_bounds R solve n (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨le,bd,?_,eq⟩
  have aux (L : List (Finset (Vertex.Row n))) (hb : ∀ F ∈ L, F.card ≤ 2*n*n + 4*n) :
      (L.map Finset.card).sum ≤ L.length * (2*n*n + 4*n) := by
    induction L with
    | nil => simp
    | cons F L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih fun G hg => hb G (List.mem_cons_of_mem _ hg))
        (hb F (List.mem_cons_self ..))
  exact (aux _ bd).trans (Nat.mul_le_mul_right _ le)

/-- Joint entry point. The numerical bound has no oracle premise.
The algorithm succeeds uniformly for every reliable finite LP routine. -/
theorem verified_reduction (S : Fin n → Rect ℚ) :
    chiF S ≤ 6 * gamma * (cliqueNumber S : ℝ) ∧
    (∃ f, Reliable S f) ∧
    ∀ f, Reliable S f →
      (calls S f).length ≤ n ∧
      ((calls S f).map Finset.card).sum ≤ n * (2*n*n + 4*n) ∧
      ∃ l, run S f = some l ∧ (∀ i, Valid S (l.get i)) ∧
        (∀ v, (∑ i, ∑ j, if v ∈ (l.get i).sets j then (l.get i).weights j else 0) = 1) ∧
        ((∑ i, ∑ j, (l.get i).weights j : ℚ) : ℝ) ≤ K * (cliqueNumber S : ℝ) ∧
        ∃ Q : ℕ, 0 < Q ∧ Q < 2^(n*(n*n)+1) ∧ ∀ i j, ∃ a : ℕ,
          a < 2^((n+1)*(n*n)+4) ∧ (a : ℚ) = Q * (l.get i).weights j := by
  refine ⟨theorem1_graph S,has_reliable S,?_⟩
  intro f hf
  obtain ⟨l,hl⟩ := run_success hf
  obtain ⟨num,_,count,_⟩ := query_size S f
  exact ⟨num,count,l,hl,actual_classes hl⟩

end RectRound.LP
