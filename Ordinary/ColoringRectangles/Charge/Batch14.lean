module

public import ColoringRectangles.Charge.Batch13

@[expose] public section

/-! Exact certificate for both signs and residues 208 through 223. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block209 : (List.range 209).all test = true :=
  makesStep 208 block208 (by decide +kernel)
private theorem block210 : (List.range 210).all test = true :=
  makesStep 209 block209 (by decide +kernel)
private theorem block211 : (List.range 211).all test = true :=
  makesStep 210 block210 (by decide +kernel)
private theorem block212 : (List.range 212).all test = true :=
  makesStep 211 block211 (by decide +kernel)
private theorem block213 : (List.range 213).all test = true :=
  makesStep 212 block212 (by decide +kernel)
private theorem block214 : (List.range 214).all test = true :=
  makesStep 213 block213 (by decide +kernel)
private theorem block215 : (List.range 215).all test = true :=
  makesStep 214 block214 (by decide +kernel)
private theorem block216 : (List.range 216).all test = true :=
  makesStep 215 block215 (by decide +kernel)
private theorem block217 : (List.range 217).all test = true :=
  makesStep 216 block216 (by decide +kernel)
private theorem block218 : (List.range 218).all test = true :=
  makesStep 217 block217 (by decide +kernel)
private theorem block219 : (List.range 219).all test = true :=
  makesStep 218 block218 (by decide +kernel)
private theorem block220 : (List.range 220).all test = true :=
  makesStep 219 block219 (by decide +kernel)
private theorem block221 : (List.range 221).all test = true :=
  makesStep 220 block220 (by decide +kernel)
private theorem block222 : (List.range 222).all test = true :=
  makesStep 221 block221 (by decide +kernel)
private theorem block223 : (List.range 223).all test = true :=
  makesStep 222 block222 (by decide +kernel)
theorem block224 : (List.range 224).all test = true :=
  makesStep 223 block223 (by decide +kernel)

end ColoringRectangles.Charge
