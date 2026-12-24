module

public import ColoringRectangles.Charge.Batch15

@[expose] public section

/-! Exact certificate for both signs and residues 240 through 255. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block241 : (List.range 241).all test = true :=
  makesStep 240 block240 (by decide +kernel)
private theorem block242 : (List.range 242).all test = true :=
  makesStep 241 block241 (by decide +kernel)
private theorem block243 : (List.range 243).all test = true :=
  makesStep 242 block242 (by decide +kernel)
private theorem block244 : (List.range 244).all test = true :=
  makesStep 243 block243 (by decide +kernel)
private theorem block245 : (List.range 245).all test = true :=
  makesStep 244 block244 (by decide +kernel)
private theorem block246 : (List.range 246).all test = true :=
  makesStep 245 block245 (by decide +kernel)
private theorem block247 : (List.range 247).all test = true :=
  makesStep 246 block246 (by decide +kernel)
private theorem block248 : (List.range 248).all test = true :=
  makesStep 247 block247 (by decide +kernel)
private theorem block249 : (List.range 249).all test = true :=
  makesStep 248 block248 (by decide +kernel)
private theorem block250 : (List.range 250).all test = true :=
  makesStep 249 block249 (by decide +kernel)
private theorem block251 : (List.range 251).all test = true :=
  makesStep 250 block250 (by decide +kernel)
private theorem block252 : (List.range 252).all test = true :=
  makesStep 251 block251 (by decide +kernel)
private theorem block253 : (List.range 253).all test = true :=
  makesStep 252 block252 (by decide +kernel)
private theorem block254 : (List.range 254).all test = true :=
  makesStep 253 block253 (by decide +kernel)
private theorem block255 : (List.range 255).all test = true :=
  makesStep 254 block254 (by decide +kernel)
theorem block256 : (List.range 256).all test = true :=
  makesStep 255 block255 (by decide +kernel)

end ColoringRectangles.Charge
