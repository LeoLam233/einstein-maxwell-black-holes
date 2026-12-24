import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3
import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_ADAPTER_R2

namespace EMClassification
noncomputable section

theorem horizon_appendix_same_full_jet_display (b : SpaceModel → ℝ) (x : SpaceModel) :
    horizonAppendixActualJet b x = Tod4.actualGraphFullJetDisplay b x := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  change (horizonAppendixActualJet b x).2.2 i = fderiv ℝ b x ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
  rw [horizon_appendix_actual_jet_reads_slope,← horizon_appendix_axis_same,endUnitAxis_basis]

end
end EMClassification
#print axioms EMClassification.horizon_appendix_same_full_jet_display
