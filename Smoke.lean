module

public import RectRound
public meta import RectRound.Driver
public meta import RectRound.Control
public meta import RectRound.Execution

@[expose] public section

/-! Executable checks using explicit LP replies on small inputs. Each
fixture is only meant for the indicated families. -/
open Finset RectRound RectRound.LP ColoringRectangles.Compression
namespace Smoke
def dots (n : ℕ) : Fin n → Rect ℚ := fun _ => ⟨0,0,0,0,le_rfl,le_rfl⟩
def corners (i : Fin 2) : Rect ℚ :=
  ⟨i.val,i.val+1,i.val,i.val+1,by linarith,by linarith⟩
def cross : Fin 2 → Rect ℚ := fun i =>
  if i = 0 then ⟨1,1,0,2,le_rfl,by norm_num⟩
  else ⟨0,2,1,1,by norm_num,le_rfl⟩
def bad {n : ℕ} : Solver n := fun _ => ⟨1,fun _ => 0⟩
def ones {n : ℕ} : Solver n := fun _ => ⟨1,fun _ => 1⟩
def halves {n : ℕ} : Solver n := fun _ => ⟨2,fun _ => 1/2⟩
def first {n : ℕ} : Solver n := fun F =>
  let U := univ.filter fun j : Fin n => (⟨{j},0,true⟩ : Vertex.Row n) ∉ F
  if h : U.Nonempty then ⟨1,fun i => if i = U.min' h then 1 else 0⟩
  else ⟨1,fun _ => 0⟩

def summary {n : ℕ} (R : Fin n → Rect ℚ) (s : Solver n) :=
  (run R s).map fun os =>
    (os.length, (os.map fun o => ∑ j, o.weights j).sum,
      List.ofFn fun v : Fin n =>
        (os.map fun o => ∑ j, if v ∈ o.sets j then o.weights j else 0).sum)

#guard summary (dots 0) bad == some (0,0,[])
#guard summary (dots 1) ones == some (1,8,[1])
#guard summary corners ones == some (1,8,[1,1])
#guard summary corners halves == none
#guard summary (dots 2) halves == some (1,16,[1,1])
#guard summary cross first == some (2,16,[1,1])
#guard summary (dots 3) first == some (3,24,[1,1,1])
#guard summary (dots 3) ones == none
#guard summary (dots 1) bad == none
#guard summary (dots 2) (fun _ => ⟨1,fun _ => 1/2⟩) == none
end Smoke
