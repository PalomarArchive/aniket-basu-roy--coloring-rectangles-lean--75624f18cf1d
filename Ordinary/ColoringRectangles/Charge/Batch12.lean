module

public import ColoringRectangles.Charge.Batch11

@[expose] public section

/-! Exact certificate for both signs and residues 176 through 191. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block177 : (List.range 177).all test = true :=
  makesStep 176 block176 (by decide +kernel)
private theorem block178 : (List.range 178).all test = true :=
  makesStep 177 block177 (by decide +kernel)
private theorem block179 : (List.range 179).all test = true :=
  makesStep 178 block178 (by decide +kernel)
private theorem block180 : (List.range 180).all test = true :=
  makesStep 179 block179 (by decide +kernel)
private theorem block181 : (List.range 181).all test = true :=
  makesStep 180 block180 (by decide +kernel)
private theorem block182 : (List.range 182).all test = true :=
  makesStep 181 block181 (by decide +kernel)
private theorem block183 : (List.range 183).all test = true :=
  makesStep 182 block182 (by decide +kernel)
private theorem block184 : (List.range 184).all test = true :=
  makesStep 183 block183 (by decide +kernel)
private theorem block185 : (List.range 185).all test = true :=
  makesStep 184 block184 (by decide +kernel)
private theorem block186 : (List.range 186).all test = true :=
  makesStep 185 block185 (by decide +kernel)
private theorem block187 : (List.range 187).all test = true :=
  makesStep 186 block186 (by decide +kernel)
private theorem block188 : (List.range 188).all test = true :=
  makesStep 187 block187 (by decide +kernel)
private theorem block189 : (List.range 189).all test = true :=
  makesStep 188 block188 (by decide +kernel)
private theorem block190 : (List.range 190).all test = true :=
  makesStep 189 block189 (by decide +kernel)
private theorem block191 : (List.range 191).all test = true :=
  makesStep 190 block190 (by decide +kernel)
theorem block192 : (List.range 192).all test = true :=
  makesStep 191 block191 (by decide +kernel)

end ColoringRectangles.Charge
