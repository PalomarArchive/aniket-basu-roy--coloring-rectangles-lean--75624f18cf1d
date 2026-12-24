module

public import ColoringRectangles.Charge.Batch04

@[expose] public section

/-! Exact certificate for both signs and residues 64 through 79. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block65 : (List.range 65).all test = true :=
  makesStep 64 block64 (by decide +kernel)
private theorem block66 : (List.range 66).all test = true :=
  makesStep 65 block65 (by decide +kernel)
private theorem block67 : (List.range 67).all test = true :=
  makesStep 66 block66 (by decide +kernel)
private theorem block68 : (List.range 68).all test = true :=
  makesStep 67 block67 (by decide +kernel)
private theorem block69 : (List.range 69).all test = true :=
  makesStep 68 block68 (by decide +kernel)
private theorem block70 : (List.range 70).all test = true :=
  makesStep 69 block69 (by decide +kernel)
private theorem block71 : (List.range 71).all test = true :=
  makesStep 70 block70 (by decide +kernel)
private theorem block72 : (List.range 72).all test = true :=
  makesStep 71 block71 (by decide +kernel)
private theorem block73 : (List.range 73).all test = true :=
  makesStep 72 block72 (by decide +kernel)
private theorem block74 : (List.range 74).all test = true :=
  makesStep 73 block73 (by decide +kernel)
private theorem block75 : (List.range 75).all test = true :=
  makesStep 74 block74 (by decide +kernel)
private theorem block76 : (List.range 76).all test = true :=
  makesStep 75 block75 (by decide +kernel)
private theorem block77 : (List.range 77).all test = true :=
  makesStep 76 block76 (by decide +kernel)
private theorem block78 : (List.range 78).all test = true :=
  makesStep 77 block77 (by decide +kernel)
private theorem block79 : (List.range 79).all test = true :=
  makesStep 78 block78 (by decide +kernel)
theorem block80 : (List.range 80).all test = true :=
  makesStep 79 block79 (by decide +kernel)

end ColoringRectangles.Charge
