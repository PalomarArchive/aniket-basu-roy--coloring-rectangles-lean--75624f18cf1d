module

public import ColoringRectangles.Charge.Batch14

@[expose] public section

/-! Exact certificate for both signs and residues 224 through 239. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block225 : (List.range 225).all test = true :=
  makesStep 224 block224 (by decide +kernel)
private theorem block226 : (List.range 226).all test = true :=
  makesStep 225 block225 (by decide +kernel)
private theorem block227 : (List.range 227).all test = true :=
  makesStep 226 block226 (by decide +kernel)
private theorem block228 : (List.range 228).all test = true :=
  makesStep 227 block227 (by decide +kernel)
private theorem block229 : (List.range 229).all test = true :=
  makesStep 228 block228 (by decide +kernel)
private theorem block230 : (List.range 230).all test = true :=
  makesStep 229 block229 (by decide +kernel)
private theorem block231 : (List.range 231).all test = true :=
  makesStep 230 block230 (by decide +kernel)
private theorem block232 : (List.range 232).all test = true :=
  makesStep 231 block231 (by decide +kernel)
private theorem block233 : (List.range 233).all test = true :=
  makesStep 232 block232 (by decide +kernel)
private theorem block234 : (List.range 234).all test = true :=
  makesStep 233 block233 (by decide +kernel)
private theorem block235 : (List.range 235).all test = true :=
  makesStep 234 block234 (by decide +kernel)
private theorem block236 : (List.range 236).all test = true :=
  makesStep 235 block235 (by decide +kernel)
private theorem block237 : (List.range 237).all test = true :=
  makesStep 236 block236 (by decide +kernel)
private theorem block238 : (List.range 238).all test = true :=
  makesStep 237 block237 (by decide +kernel)
private theorem block239 : (List.range 239).all test = true :=
  makesStep 238 block238 (by decide +kernel)
theorem block240 : (List.range 240).all test = true :=
  makesStep 239 block239 (by decide +kernel)

end ColoringRectangles.Charge
