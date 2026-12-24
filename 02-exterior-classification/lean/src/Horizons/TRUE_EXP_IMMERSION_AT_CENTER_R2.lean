import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- At zero parameters the actual geodesic exponential recovers the
chosen three tangent vectors exactly as its derivative. -/
theorem horizon_true_exp_immersion_at_center
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (P : SpaceModel →L[ℝ] SpaceTimeModel) :
    let W := fun x : SpaceModel => A.exp (z,P x)
    W 0 = z ∧ ContDiffAt ℝ (1+1) W 0 ∧ HasFDerivAt W P 0 := by
  let W := fun x : SpaceModel => A.exp (z,P x)
  let I := fun x : SpaceModel => ((z,P x) : GeodesicState)
  let L := (0 : SpaceModel →L[ℝ] SpaceTimeModel).prod P
  have hI0 : I 0 = (z,0) := by simp [I]
  have hI : HasFDerivAt I L 0 := (hasFDerivAt_const _ _).prodMk P.hasFDerivAt
  have hId : ContDiffAt ℝ (1+1) I 0 := contDiffAt_const.prodMk P.contDiff.contDiffAt
  have hJ : ContDiffAt ℝ (1+1) A.joint (I 0) := hI0.symm ▸ A.joint_regular A.domain_mem
  have hD : HasFDerivAt A.joint (ActualChartIVP.shear : GeodesicState →L[ℝ] GeodesicState) (I 0) :=
    hI0.symm ▸ A.joint_deriv_rest
  have h := (hD.comp 0 hI).snd
  have hL :
      (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).comp
        ((ActualChartIVP.shear : GeodesicState →L[ℝ] GeodesicState).comp L) = P := by
    apply ContinuousLinearMap.ext
    intro x
    change (0 : SpaceTimeModel) + P x = P x
    exact zero_add _
  rw [hL] at h
  have h0 : W 0 = z := by
    have hRest := congrArg Prod.snd A.joint_rest
    change A.exp (z,0) = z at hRest
    change A.exp (z,P 0) = z
    rw [map_zero]
    exact hRest
  exact ⟨h0,(hJ.comp 0 hId).snd,h⟩

end
end EMClassification
#print axioms EMClassification.horizon_true_exp_immersion_at_center

