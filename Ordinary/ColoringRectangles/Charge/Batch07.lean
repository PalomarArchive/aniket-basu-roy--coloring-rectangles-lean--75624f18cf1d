module

public import ColoringRectangles.Charge.Batch06

@[expose] public section

/-! Exact certificate for both signs and residues 96 through 111. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block97 : (List.range 97).all test = true :=
  makesStep 96 block96 (by decide +kernel)
private theorem block98 : (List.range 98).all test = true :=
  makesStep 97 block97 (by decide +kernel)
private theorem block99 : (List.range 99).all test = true :=
  makesStep 98 block98 (by decide +kernel)
private theorem block100 : (List.range 100).all test = true :=
  makesStep 99 block99 (by decide +kernel)
private theorem block101 : (List.range 101).all test = true :=
  makesStep 100 block100 (by decide +kernel)
private theorem block102 : (List.range 102).all test = true :=
  makesStep 101 block101 (by decide +kernel)
private theorem block103 : (List.range 103).all test = true :=
  makesStep 102 block102 (by decide +kernel)
private theorem block104 : (List.range 104).all test = true :=
  makesStep 103 block103 (by decide +kernel)
private theorem block105 : (List.range 105).all test = true :=
  makesStep 104 block104 (by decide +kernel)
private theorem block106 : (List.range 106).all test = true :=
  makesStep 105 block105 (by decide +kernel)
private theorem block107 : (List.range 107).all test = true :=
  makesStep 106 block106 (by decide +kernel)
private theorem block108 : (List.range 108).all test = true :=
  makesStep 107 block107 (by decide +kernel)
private theorem block109 : (List.range 109).all test = true :=
  makesStep 108 block108 (by decide +kernel)
private theorem block110 : (List.range 110).all test = true :=
  makesStep 109 block109 (by decide +kernel)
private theorem block111 : (List.range 111).all test = true :=
  makesStep 110 block110 (by decide +kernel)
theorem block112 : (List.range 112).all test = true :=
  makesStep 111 block111 (by decide +kernel)

end ColoringRectangles.Charge
