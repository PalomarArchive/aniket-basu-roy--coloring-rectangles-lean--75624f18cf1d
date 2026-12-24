module

public import ColoringRectangles.Charge
public meta import ColoringRectangles.Charge.Definitions

@[expose] public section

/-!
Emit the denominator, then q and both scaled charges in increasing order of q.
The column order is positive, negative. This check complements the theorems
in ColoringRectangles.Charge and uses the same definitions.
-/

open ColoringRectangles.Charge

#eval show IO Unit from do
  IO.println D
  for q in List.range 256 do
    IO.println s!"{q} {scaled q true} {scaled q false}"
