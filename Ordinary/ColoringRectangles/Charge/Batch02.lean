module

public import ColoringRectangles.Charge.Batch01

@[expose] public section

/-! Exact certificate for both signs and residues 16 through 31. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block17 : (List.range 17).all test = true :=
  makesStep 16 block16 (by decide +kernel)
private theorem block18 : (List.range 18).all test = true :=
  makesStep 17 block17 (by decide +kernel)
private theorem block19 : (List.range 19).all test = true :=
  makesStep 18 block18 (by decide +kernel)
private theorem block20 : (List.range 20).all test = true :=
  makesStep 19 block19 (by decide +kernel)
private theorem block21 : (List.range 21).all test = true :=
  makesStep 20 block20 (by decide +kernel)
private theorem block22 : (List.range 22).all test = true :=
  makesStep 21 block21 (by decide +kernel)
private theorem block23 : (List.range 23).all test = true :=
  makesStep 22 block22 (by decide +kernel)
private theorem block24 : (List.range 24).all test = true :=
  makesStep 23 block23 (by decide +kernel)
private theorem block25 : (List.range 25).all test = true :=
  makesStep 24 block24 (by decide +kernel)
private theorem block26 : (List.range 26).all test = true :=
  makesStep 25 block25 (by decide +kernel)
private theorem block27 : (List.range 27).all test = true :=
  makesStep 26 block26 (by decide +kernel)
private theorem block28 : (List.range 28).all test = true :=
  makesStep 27 block27 (by decide +kernel)
private theorem block29 : (List.range 29).all test = true :=
  makesStep 28 block28 (by decide +kernel)
private theorem block30 : (List.range 30).all test = true :=
  makesStep 29 block29 (by decide +kernel)
private theorem block31 : (List.range 31).all test = true :=
  makesStep 30 block30 (by decide +kernel)
theorem block32 : (List.range 32).all test = true :=
  makesStep 31 block31 (by decide +kernel)

end ColoringRectangles.Charge
