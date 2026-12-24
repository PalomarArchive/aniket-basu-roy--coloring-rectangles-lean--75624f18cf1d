module

public import ColoringRectangles.Charge.Batch07

@[expose] public section

/-! Exact certificate for both signs and residues 112 through 127. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block113 : (List.range 113).all test = true :=
  makesStep 112 block112 (by decide +kernel)
private theorem block114 : (List.range 114).all test = true :=
  makesStep 113 block113 (by decide +kernel)
private theorem block115 : (List.range 115).all test = true :=
  makesStep 114 block114 (by decide +kernel)
private theorem block116 : (List.range 116).all test = true :=
  makesStep 115 block115 (by decide +kernel)
private theorem block117 : (List.range 117).all test = true :=
  makesStep 116 block116 (by decide +kernel)
private theorem block118 : (List.range 118).all test = true :=
  makesStep 117 block117 (by decide +kernel)
private theorem block119 : (List.range 119).all test = true :=
  makesStep 118 block118 (by decide +kernel)
private theorem block120 : (List.range 120).all test = true :=
  makesStep 119 block119 (by decide +kernel)
private theorem block121 : (List.range 121).all test = true :=
  makesStep 120 block120 (by decide +kernel)
private theorem block122 : (List.range 122).all test = true :=
  makesStep 121 block121 (by decide +kernel)
private theorem block123 : (List.range 123).all test = true :=
  makesStep 122 block122 (by decide +kernel)
private theorem block124 : (List.range 124).all test = true :=
  makesStep 123 block123 (by decide +kernel)
private theorem block125 : (List.range 125).all test = true :=
  makesStep 124 block124 (by decide +kernel)
private theorem block126 : (List.range 126).all test = true :=
  makesStep 125 block125 (by decide +kernel)
private theorem block127 : (List.range 127).all test = true :=
  makesStep 126 block126 (by decide +kernel)
theorem block128 : (List.range 128).all test = true :=
  makesStep 127 block127 (by decide +kernel)

end ColoringRectangles.Charge
