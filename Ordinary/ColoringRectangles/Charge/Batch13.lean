module

public import ColoringRectangles.Charge.Batch12

@[expose] public section

/-! Exact certificate for both signs and residues 192 through 207. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block193 : (List.range 193).all test = true :=
  makesStep 192 block192 (by decide +kernel)
private theorem block194 : (List.range 194).all test = true :=
  makesStep 193 block193 (by decide +kernel)
private theorem block195 : (List.range 195).all test = true :=
  makesStep 194 block194 (by decide +kernel)
private theorem block196 : (List.range 196).all test = true :=
  makesStep 195 block195 (by decide +kernel)
private theorem block197 : (List.range 197).all test = true :=
  makesStep 196 block196 (by decide +kernel)
private theorem block198 : (List.range 198).all test = true :=
  makesStep 197 block197 (by decide +kernel)
private theorem block199 : (List.range 199).all test = true :=
  makesStep 198 block198 (by decide +kernel)
private theorem block200 : (List.range 200).all test = true :=
  makesStep 199 block199 (by decide +kernel)
private theorem block201 : (List.range 201).all test = true :=
  makesStep 200 block200 (by decide +kernel)
private theorem block202 : (List.range 202).all test = true :=
  makesStep 201 block201 (by decide +kernel)
private theorem block203 : (List.range 203).all test = true :=
  makesStep 202 block202 (by decide +kernel)
private theorem block204 : (List.range 204).all test = true :=
  makesStep 203 block203 (by decide +kernel)
private theorem block205 : (List.range 205).all test = true :=
  makesStep 204 block204 (by decide +kernel)
private theorem block206 : (List.range 206).all test = true :=
  makesStep 205 block205 (by decide +kernel)
private theorem block207 : (List.range 207).all test = true :=
  makesStep 206 block206 (by decide +kernel)
theorem block208 : (List.range 208).all test = true :=
  makesStep 207 block207 (by decide +kernel)

end ColoringRectangles.Charge
