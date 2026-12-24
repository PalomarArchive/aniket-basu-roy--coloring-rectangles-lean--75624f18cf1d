module

public import ColoringRectangles.Charge.Definitions

@[expose] public section

/-! Exact certificate for both signs and residues 0 through 15. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block1 : (List.range 1).all test = true :=
  makesStep 0 block0 (by decide +kernel)
private theorem block2 : (List.range 2).all test = true :=
  makesStep 1 block1 (by decide +kernel)
private theorem block3 : (List.range 3).all test = true :=
  makesStep 2 block2 (by decide +kernel)
private theorem block4 : (List.range 4).all test = true :=
  makesStep 3 block3 (by decide +kernel)
private theorem block5 : (List.range 5).all test = true :=
  makesStep 4 block4 (by decide +kernel)
private theorem block6 : (List.range 6).all test = true :=
  makesStep 5 block5 (by decide +kernel)
private theorem block7 : (List.range 7).all test = true :=
  makesStep 6 block6 (by decide +kernel)
private theorem block8 : (List.range 8).all test = true :=
  makesStep 7 block7 (by decide +kernel)
private theorem block9 : (List.range 9).all test = true :=
  makesStep 8 block8 (by decide +kernel)
private theorem block10 : (List.range 10).all test = true :=
  makesStep 9 block9 (by decide +kernel)
private theorem block11 : (List.range 11).all test = true :=
  makesStep 10 block10 (by decide +kernel)
private theorem block12 : (List.range 12).all test = true :=
  makesStep 11 block11 (by decide +kernel)
private theorem block13 : (List.range 13).all test = true :=
  makesStep 12 block12 (by decide +kernel)
private theorem block14 : (List.range 14).all test = true :=
  makesStep 13 block13 (by decide +kernel)
private theorem block15 : (List.range 15).all test = true :=
  makesStep 14 block14 (by decide +kernel)
theorem block16 : (List.range 16).all test = true :=
  makesStep 15 block15 (by decide +kernel)

end ColoringRectangles.Charge
