import TOD6_OTHER_END_ACTUAL_CORNER_COALESCENCE_RATES_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Translate the physical metric derivative of the squared gap to
the exact log-gap derivative on the same corner trajectory. The proof
never divides by a uniform lower bound on the separation. -/
theorem other_end_actual_corner_log_gap_from_same_squared_gap
    (d : ℝ → ℝ) (s a : ℝ) (hPos : 0 < d s)
    (hSq : HasDerivAt (fun t => (d t)^2) ((d s)^2*a) s) :
    HasDerivAt (fun t => Real.log (d t)) (a/2) s := by
  have hLog := (hSq.log (pow_ne_zero 2 hPos.ne')).const_mul (1/2:ℝ)
  have hV : (1/2:ℝ) * ((d s)^2*a/(d s)^2) = a/2 := by
    field_simp [hPos.ne']
  have hEquiv : (fun t => Real.log (d t)) =
      (fun t => (1/2:ℝ) * Real.log ((d t)^2)) := by
    funext t
    rw [Real.log_pow]
    norm_num
    ring
  rw [hEquiv]
  exact hV ▸ hLog

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_log_gap_from_same_squared_gap


