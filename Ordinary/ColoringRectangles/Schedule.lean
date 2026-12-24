module

public import ColoringRectangles.Row
public import ColoringRectangles.WitnessBridge

@[expose] public section

namespace ColoringRectangles
open Geometry WitnessBridge Totals Charge
variable {α : Type}

def promotedAt (P : α → Placed) (d : Bool) (h : Nat) (i : α) : Prop :=
  (P i).size = 2^h ∧ (P i).base = false ∧ (P i).sign = d

/-- The scale tests for a fixed target, expressed on the original indexed family.
A witness of this record does not give a charge estimate or a promotion tree. -/
structure Schedule (F : Family α) (P : α → Placed) (t : α) : Prop where
  tests : ∀ d h, (P t).size ≤ 2^h → ∃ Q S,
    Tests F t d h (decide ((P t).size < 2^h)) (promotedAt P d) Q S
  failed : ∀ d, count F.L (fun i => Row.early (P t) (P i) d) ≤ 2*theta d*(P t).size

end ColoringRectangles
