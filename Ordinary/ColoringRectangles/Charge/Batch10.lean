module

public import ColoringRectangles.Charge.Batch09

@[expose] public section

/-! Exact certificate for both signs and residues 144 through 159. -/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
private theorem block145 : (List.range 145).all test = true :=
  makesStep 144 block144 (by decide +kernel)
private theorem block146 : (List.range 146).all test = true :=
  makesStep 145 block145 (by decide +kernel)
private theorem block147 : (List.range 147).all test = true :=
  makesStep 146 block146 (by decide +kernel)
private theorem block148 : (List.range 148).all test = true :=
  makesStep 147 block147 (by decide +kernel)
private theorem block149 : (List.range 149).all test = true :=
  makesStep 148 block148 (by decide +kernel)
private theorem block150 : (List.range 150).all test = true :=
  makesStep 149 block149 (by decide +kernel)
private theorem block151 : (List.range 151).all test = true :=
  makesStep 150 block150 (by decide +kernel)
private theorem block152 : (List.range 152).all test = true :=
  makesStep 151 block151 (by decide +kernel)
private theorem block153 : (List.range 153).all test = true :=
  makesStep 152 block152 (by decide +kernel)
private theorem block154 : (List.range 154).all test = true :=
  makesStep 153 block153 (by decide +kernel)
private theorem block155 : (List.range 155).all test = true :=
  makesStep 154 block154 (by decide +kernel)
private theorem block156 : (List.range 156).all test = true :=
  makesStep 155 block155 (by decide +kernel)
private theorem block157 : (List.range 157).all test = true :=
  makesStep 156 block156 (by decide +kernel)
private theorem block158 : (List.range 158).all test = true :=
  makesStep 157 block157 (by decide +kernel)
private theorem block159 : (List.range 159).all test = true :=
  makesStep 158 block158 (by decide +kernel)
theorem block160 : (List.range 160).all test = true :=
  makesStep 159 block159 (by decide +kernel)

end ColoringRectangles.Charge
