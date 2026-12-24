module

public import ColoringRectangles.Charge.Batch10

@[expose] public section

/-! Exact certificate for both signs and residues 160 through 175. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block161 : (List.range 161).all test = true :=
  makesStep 160 block160 (by decide +kernel)
private theorem block162 : (List.range 162).all test = true :=
  makesStep 161 block161 (by decide +kernel)
private theorem block163 : (List.range 163).all test = true :=
  makesStep 162 block162 (by decide +kernel)
private theorem block164 : (List.range 164).all test = true :=
  makesStep 163 block163 (by decide +kernel)
private theorem block165 : (List.range 165).all test = true :=
  makesStep 164 block164 (by decide +kernel)
private theorem block166 : (List.range 166).all test = true :=
  makesStep 165 block165 (by decide +kernel)
private theorem block167 : (List.range 167).all test = true :=
  makesStep 166 block166 (by decide +kernel)
private theorem block168 : (List.range 168).all test = true :=
  makesStep 167 block167 (by decide +kernel)
private theorem block169 : (List.range 169).all test = true :=
  makesStep 168 block168 (by decide +kernel)
private theorem block170 : (List.range 170).all test = true :=
  makesStep 169 block169 (by decide +kernel)
private theorem block171 : (List.range 171).all test = true :=
  makesStep 170 block170 (by decide +kernel)
private theorem block172 : (List.range 172).all test = true :=
  makesStep 171 block171 (by decide +kernel)
private theorem block173 : (List.range 173).all test = true :=
  makesStep 172 block172 (by decide +kernel)
private theorem block174 : (List.range 174).all test = true :=
  makesStep 173 block173 (by decide +kernel)
private theorem block175 : (List.range 175).all test = true :=
  makesStep 174 block174 (by decide +kernel)
theorem block176 : (List.range 176).all test = true :=
  makesStep 175 block175 (by decide +kernel)

end ColoringRectangles.Charge
