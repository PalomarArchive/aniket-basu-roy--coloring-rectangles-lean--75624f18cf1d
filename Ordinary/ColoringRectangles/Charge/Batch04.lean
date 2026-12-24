module

public import ColoringRectangles.Charge.Batch03

@[expose] public section

/-! Exact certificate for both signs and residues 48 through 63. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block49 : (List.range 49).all test = true :=
  makesStep 48 block48 (by decide +kernel)
private theorem block50 : (List.range 50).all test = true :=
  makesStep 49 block49 (by decide +kernel)
private theorem block51 : (List.range 51).all test = true :=
  makesStep 50 block50 (by decide +kernel)
private theorem block52 : (List.range 52).all test = true :=
  makesStep 51 block51 (by decide +kernel)
private theorem block53 : (List.range 53).all test = true :=
  makesStep 52 block52 (by decide +kernel)
private theorem block54 : (List.range 54).all test = true :=
  makesStep 53 block53 (by decide +kernel)
private theorem block55 : (List.range 55).all test = true :=
  makesStep 54 block54 (by decide +kernel)
private theorem block56 : (List.range 56).all test = true :=
  makesStep 55 block55 (by decide +kernel)
private theorem block57 : (List.range 57).all test = true :=
  makesStep 56 block56 (by decide +kernel)
private theorem block58 : (List.range 58).all test = true :=
  makesStep 57 block57 (by decide +kernel)
private theorem block59 : (List.range 59).all test = true :=
  makesStep 58 block58 (by decide +kernel)
private theorem block60 : (List.range 60).all test = true :=
  makesStep 59 block59 (by decide +kernel)
private theorem block61 : (List.range 61).all test = true :=
  makesStep 60 block60 (by decide +kernel)
private theorem block62 : (List.range 62).all test = true :=
  makesStep 61 block61 (by decide +kernel)
private theorem block63 : (List.range 63).all test = true :=
  makesStep 62 block62 (by decide +kernel)
theorem block64 : (List.range 64).all test = true :=
  makesStep 63 block63 (by decide +kernel)

end ColoringRectangles.Charge
