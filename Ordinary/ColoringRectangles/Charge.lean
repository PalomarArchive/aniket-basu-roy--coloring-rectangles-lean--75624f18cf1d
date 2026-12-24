module

public import ColoringRectangles.Charge.Batch16

@[expose] public section

/-!
# The exact maximum over all 512 cases

The definitions are in Charge/Definitions.lean. Batch01 through Batch16
check each sign at each residue by kernel reduction. The imports form a
chain to limit peak memory during the build.
-/
namespace ColoringRectangles.Charge

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

private theorem allCases : (List.range 256).all test = true := block256

theorem charge_le_peak (q : Nat) (hq : q < 256) (d : Bool) :
    scaled q d ≤ peak := by
  have both : scaled q true ≤ peak ∧ scaled q false ≤ peak :=
    of_decide_eq_true (List.all_eq_true.mp allCases q (List.mem_range.mpr hq))
  cases d
  · exact both.2
  · exact both.1

theorem charge_bound (q : Nat) (hq : q < 256) (d : Bool) :
    5 * scaled q d < 18493 * D :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 (charge_le_peak q hq d)) peak_fraction.2

theorem peak_attained :
    scaled 112 false = peak ∧ scaled 240 false = peak := by decide +kernel

end ColoringRectangles.Charge
