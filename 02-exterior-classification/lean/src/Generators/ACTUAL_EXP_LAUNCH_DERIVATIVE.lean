import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Function
namespace EMClassification
noncomputable section

theorem ActualChartIVP.exp_same_launch_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) {F W : E → SpaceTimeModel}
    {D_F D_W : E →L[ℝ] SpaceTimeModel} {p : E}
    (hF : HasFDerivAt F D_F p) (hW : HasFDerivAt W D_W p)
    (hFp : F p = z) (hWp : W p = 0) :
    HasFDerivAt (fun u => A.exp (F u,W u)) (D_F+D_W) p := by
  let J := fun u : E => (F u,W u)
  have hJ : HasFDerivAt J (D_F.prod D_W) p := hF.prodMk hW
  have hp : J p = (z,0) := Prod.ext hFp hWp
  have hE : HasFDerivAt A.exp
      ((ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel) +
        (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel)) (J p) :=
    hp.symm ▸ A.joint_deriv_rest.snd
  have hj := hE.comp p hJ
  have hEq : ((ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel) +
      (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel)).comp (D_F.prod D_W) =
      D_F+D_W := by
    ext x : 1
    rfl
  rwa [hEq] at hj

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.exp_same_launch_hasFDerivAt