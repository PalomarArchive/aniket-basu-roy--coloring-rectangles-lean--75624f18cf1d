module

public import ColoringRectangles.Charge.Batch02

@[expose] public section

/-! Exact certificate for both signs and residues 32 through 47. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block33 : (List.range 33).all test = true :=
  makesStep 32 block32 (by decide +kernel)
private theorem block34 : (List.range 34).all test = true :=
  makesStep 33 block33 (by decide +kernel)
private theorem block35 : (List.range 35).all test = true :=
  makesStep 34 block34 (by decide +kernel)
private theorem block36 : (List.range 36).all test = true :=
  makesStep 35 block35 (by decide +kernel)
private theorem block37 : (List.range 37).all test = true :=
  makesStep 36 block36 (by decide +kernel)
private theorem block38 : (List.range 38).all test = true :=
  makesStep 37 block37 (by decide +kernel)
private theorem block39 : (List.range 39).all test = true :=
  makesStep 38 block38 (by decide +kernel)
private theorem block40 : (List.range 40).all test = true :=
  makesStep 39 block39 (by decide +kernel)
private theorem block41 : (List.range 41).all test = true :=
  makesStep 40 block40 (by decide +kernel)
private theorem block42 : (List.range 42).all test = true :=
  makesStep 41 block41 (by decide +kernel)
private theorem block43 : (List.range 43).all test = true :=
  makesStep 42 block42 (by decide +kernel)
private theorem block44 : (List.range 44).all test = true :=
  makesStep 43 block43 (by decide +kernel)
private theorem block45 : (List.range 45).all test = true :=
  makesStep 44 block44 (by decide +kernel)
private theorem block46 : (List.range 46).all test = true :=
  makesStep 45 block45 (by decide +kernel)
private theorem block47 : (List.range 47).all test = true :=
  makesStep 46 block46 (by decide +kernel)
theorem block48 : (List.range 48).all test = true :=
  makesStep 47 block47 (by decide +kernel)

end ColoringRectangles.Charge
