module

public import ColoringRectangles.Charge.Batch05

@[expose] public section

/-! Exact certificate for both signs and residues 80 through 95. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block81 : (List.range 81).all test = true :=
  makesStep 80 block80 (by decide +kernel)
private theorem block82 : (List.range 82).all test = true :=
  makesStep 81 block81 (by decide +kernel)
private theorem block83 : (List.range 83).all test = true :=
  makesStep 82 block82 (by decide +kernel)
private theorem block84 : (List.range 84).all test = true :=
  makesStep 83 block83 (by decide +kernel)
private theorem block85 : (List.range 85).all test = true :=
  makesStep 84 block84 (by decide +kernel)
private theorem block86 : (List.range 86).all test = true :=
  makesStep 85 block85 (by decide +kernel)
private theorem block87 : (List.range 87).all test = true :=
  makesStep 86 block86 (by decide +kernel)
private theorem block88 : (List.range 88).all test = true :=
  makesStep 87 block87 (by decide +kernel)
private theorem block89 : (List.range 89).all test = true :=
  makesStep 88 block88 (by decide +kernel)
private theorem block90 : (List.range 90).all test = true :=
  makesStep 89 block89 (by decide +kernel)
private theorem block91 : (List.range 91).all test = true :=
  makesStep 90 block90 (by decide +kernel)
private theorem block92 : (List.range 92).all test = true :=
  makesStep 91 block91 (by decide +kernel)
private theorem block93 : (List.range 93).all test = true :=
  makesStep 92 block92 (by decide +kernel)
private theorem block94 : (List.range 94).all test = true :=
  makesStep 93 block93 (by decide +kernel)
private theorem block95 : (List.range 95).all test = true :=
  makesStep 94 block94 (by decide +kernel)
theorem block96 : (List.range 96).all test = true :=
  makesStep 95 block95 (by decide +kernel)

end ColoringRectangles.Charge
