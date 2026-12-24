module

public import ColoringRectangles.Charge.Batch08

@[expose] public section

/-! Exact certificate for both signs and residues 128 through 143. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block129 : (List.range 129).all test = true :=
  makesStep 128 block128 (by decide +kernel)
private theorem block130 : (List.range 130).all test = true :=
  makesStep 129 block129 (by decide +kernel)
private theorem block131 : (List.range 131).all test = true :=
  makesStep 130 block130 (by decide +kernel)
private theorem block132 : (List.range 132).all test = true :=
  makesStep 131 block131 (by decide +kernel)
private theorem block133 : (List.range 133).all test = true :=
  makesStep 132 block132 (by decide +kernel)
private theorem block134 : (List.range 134).all test = true :=
  makesStep 133 block133 (by decide +kernel)
private theorem block135 : (List.range 135).all test = true :=
  makesStep 134 block134 (by decide +kernel)
private theorem block136 : (List.range 136).all test = true :=
  makesStep 135 block135 (by decide +kernel)
private theorem block137 : (List.range 137).all test = true :=
  makesStep 136 block136 (by decide +kernel)
private theorem block138 : (List.range 138).all test = true :=
  makesStep 137 block137 (by decide +kernel)
private theorem block139 : (List.range 139).all test = true :=
  makesStep 138 block138 (by decide +kernel)
private theorem block140 : (List.range 140).all test = true :=
  makesStep 139 block139 (by decide +kernel)
private theorem block141 : (List.range 141).all test = true :=
  makesStep 140 block140 (by decide +kernel)
private theorem block142 : (List.range 142).all test = true :=
  makesStep 141 block141 (by decide +kernel)
private theorem block143 : (List.range 143).all test = true :=
  makesStep 142 block142 (by decide +kernel)
theorem block144 : (List.range 144).all test = true :=
  makesStep 143 block143 (by decide +kernel)

end ColoringRectangles.Charge
