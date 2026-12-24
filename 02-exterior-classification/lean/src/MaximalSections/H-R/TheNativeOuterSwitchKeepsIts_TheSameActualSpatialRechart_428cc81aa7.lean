import C30RTod5RealAnnularCutoffUsesTheSameStationaryTransitionAndActualShiftR3
import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3
import C30RTod5TheSamePhysicalCappedTubesProduceTheModelOfTheActualTruncationR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The unrotated time leg is unchanged by a genuine spatial
rechart. Thus a Cartesian estimate for the genuine ADM interpolation
continues in the exactly same interpolation of its polar matrix
endpoints, with no smallness condition on the polar Jacobian. -/
theorem c30rTod5_the_true_flat_outer_switch_keeps_its_cartesian_time_one_cone_in_any_actual_spatial_rechart
    (J:Matrix Ix3 Ix3 ℝ)(G M G₀ M₀:Matrix Ix4 Ix4 ℝ)(χ:ℝ)
    (Gu:IsUnit G.det)(Mu:IsUnit M.det)(Gu₀:IsUnit G₀.det)(Mu₀:IsUnit M₀.det)
    (Gs:G.transpose=G)(Ms:M.transpose=M)(Gs₀:G₀.transpose=G₀)(Ms₀:M₀.transpose=M₀)
    (Gt:(G⁻¹) 0 0<0)(Mt:(M⁻¹) 0 0<0)(Gt₀:(G₀⁻¹) 0 0<0)(Mt₀:(M₀⁻¹) 0 0<0)
    (g m g₀ m₀:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Gr:∀u v,actualFillingPair4 G u v=graphMinkowskiPair (g u) (g v))
    (Mr:∀u v,actualFillingPair4 M u v=graphMinkowskiPair (m u) (m v))
    (Gr₀:∀u v,actualFillingPair4 G₀ u v=graphMinkowskiPair (g₀ u) (g₀ v))
    (Mr₀:∀u v,actualFillingPair4 M₀ u v=graphMinkowskiPair (m₀ u) (m₀ v))
    (Gread:G=(actualFillingStationaryBlock J).transpose*G₀*actualFillingStationaryBlock J)
    (Mread:M=(actualFillingStationaryBlock J).transpose*M₀*actualFillingStationaryBlock J)
    (neg:actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G₀ M₀ χ) (eAxis 0) (eAxis 0)<0):
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) (eAxis 0) (eAxis 0)<0:=by
  let P:=actualFillingStationaryBlock J
  have tc:=c30rTod5_the_actual_native_annular_cutoff_respects_the_real_stationary_overlap_at_every_shift_parameter
    J G M G₀ M₀ χ 1 Gu Mu Gu₀ Mu₀ Gs Ms Gs₀ Ms₀ Gt Mt Gt₀ Mt₀ g m g₀ m₀ Gr Mr Gr₀ Mr₀ Gread Mread
  have eq:c30rTod5GenuineNativeTemporalCutoff G M χ=
      P.transpose*c30rTod5GenuineNativeTemporalCutoff G₀ M₀ χ*P:=tc
  have E:actualFillingHeightMatrixApply P (eAxis 0)=eAxis 0:=by
    apply PiLp.ext
    intro i
    rw [show (actualFillingHeightMatrixApply P (eAxis 0)) i=(P.mulVec (fun j=>(eAxis 0) j)) i from rfl]
    rw [Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
    cases i using Fin.cases <;> simp [P,actualFillingStationaryBlock,eAxis]
  rw [eq,actualFilling_matrix_pair_same_congruence,E]
  exact neg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_flat_outer_switch_keeps_its_cartesian_time_one_cone_in_any_actual_spatial_rechart
