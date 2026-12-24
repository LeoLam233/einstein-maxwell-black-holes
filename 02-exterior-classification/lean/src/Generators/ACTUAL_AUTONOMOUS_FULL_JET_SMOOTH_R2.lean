import TOD6_HORIZON_GENERATOR_ACTUAL_AUTONOMOUS_TUBE_FIRST_JET_R7

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first jet of the actual two-stage construction is smooth
as a joint function of the stationary frame state and transverse
parameters, when the longitudinal velocity obeys the autonomous
frame equation. Further transverse derivatives are of this very
map, not derivatives of a separate family at each orbit time. -/
theorem horizon_actual_autonomous_full_jet_smooth
    (F₀ : P × E → F) (X : P → P) (U : Set (P × E)) (V : Set P)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F₀ U) (hX : ContDiffOn ℝ ∞ X V)
    (hMap : MapsTo Prod.fst U V) (u : ℝ) (v : E) :
    ContDiffOn ℝ ∞ (fun q : P × E => fderiv ℝ F₀ q (u • X q.1,v)) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F₀) U :=
    fun x hx => ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
  have hX' : ContDiffOn ℝ ∞ (fun q : P × E => X q.1) U :=
    hX.comp contDiff_fst.contDiffOn hMap
  exact hD.clm_apply ((contDiffOn_const.smul hX').prodMk contDiffOn_const)

end
end EMClassification
#print axioms EMClassification.horizon_actual_autonomous_full_jet_smooth
