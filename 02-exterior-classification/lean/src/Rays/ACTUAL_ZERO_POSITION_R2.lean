import RAY_ACTUAL_REVERSE_TIME_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualChartIVP

variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  (A : ActualChartIVP G O z)

def reversePosition (u : ℝ × GeodesicState) : SpaceTimeModel :=
  A.exp (geodesicStateScale (-u.1) u.2)

theorem reversePosition_regular {u : ℝ × GeodesicState}
    (hu : geodesicStateScale (-u.1) u.2 ∈ A.domain) :
    ContDiffAt ℝ (1+1) A.reversePosition u :=
  ((A.joint_regular hu).snd).comp u
    (stateScale_joint _ _ contDiffAt_fst.neg contDiffAt_snd)

theorem reversePosition_read {u : ℝ × GeodesicState}
    (hu : geodesicStateScale (-u.1) u.2 ∈ A.domain) :
    A.reversePosition u = (A.reverseAt u).1 := by
  exact (A.unitArc_one hu).symm

theorem reversePosition_at_rest (v : SpaceTimeModel) :
    A.reversePosition (0,(z,v)) = z := by
  have h := congrArg Prod.snd A.joint_rest
  simpa only [reversePosition, joint, geodesicStateScale_apply, neg_zero, zero_smul] using h

theorem exp_deriv_rest_fst (v : SpaceTimeModel) :
    fderiv ℝ A.exp (z,0) (v,0) = v := by
  have h : HasFDerivAt A.exp
      ((ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).comp
        (shear : GeodesicState →L[ℝ] GeodesicState)) (z,0) := A.joint_deriv_rest.snd
  rw [h.fderiv]
  change v + 0 = v
  exact add_zero v

end ActualChartIVP
end
end EMClassification

#print axioms EMClassification.ActualChartIVP.reversePosition_regular
#print axioms EMClassification.ActualChartIVP.reversePosition_read
#print axioms EMClassification.ActualChartIVP.reversePosition_at_rest
#print axioms EMClassification.ActualChartIVP.exp_deriv_rest_fst
