import TOD6_HORIZON_GENERATOR_WRITTEN_TUBE_CLOCK_ORIENTATION
import Mathlib.Tactic.Ring

namespace EMClassification

/-- Exact original square in the Fermi tube with the unchanged null
    slots. This is the physical square, before affine rescaling. -/
theorem horizon_actual_lift_written_quadratic
    (G : Cov2) (x N U B : SpaceTimeModel) (s' r' : ℝ)
    (hSym : ∀ v w, chartB G x v w = chartB G x w v)
    (hNN : chartB G x N N = 0)
    (hNB : chartB G x N B = 0) :
    chartB G x (s' • U+B+r' • N) (s' • U+B+r' • N) =
      (s')^2*chartB G x U U + 2*s'*chartB G x U B +
      2*s'*r'*chartB G x N U + chartB G x B B := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hNN,hNB]
  rw [show chartB G x B N = 0 from (hSym B N).trans hNB,hSym U N,hSym B U]
  ring

end EMClassification
#print axioms EMClassification.horizon_actual_lift_written_quadratic