import C30RSeatHorizontalStationaryFlux
import C30RSeatHorizontalClockGerm
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NONSTATIONARY_EQUATION_LIMIT_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinWeak
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_writing_a_time_height_includes_exactly_one_actual_stationary_translation
    (x : SpaceModel) (h : ℝ) :
    actualAxisRepack.symm (h,x)=actualAxisRepack.symm (0,x)+h • eAxis 0 := by
  apply actualAxisRepack.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_translate,ContinuousLinearEquiv.apply_symm_apply]
  simp

/-- The frozen time derivative of each of the four original sharp
fluxes is zero in its original stationary physical product, at every
actual slope and height. The stationary product condition is derived
from the same original source room, not attached to the limiting
height. This statement never discards a time derivative in an affine
tilt before changing back to the stationary chart. -/
theorem c30rTod5_the_actual_raw_sharp_field_has_zero_native_frozen_time_source_in_its_own_product
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (J : ActualGraphFullJet)
    (inside : c30rInsideSource H p (actualAxisRepack.symm (0,J.1))) :
    actualGraphVerticalOriginalLowerSource (c30rGSharpFromOriginal D Q p s) J=0 := by
  let G := c30rGSharpFromOriginal D Q p s
  let A := actualAxisRepack.symm ((0:ℝ),J.1)
  have same (q : ℝ) : G (actualAxisRepack.symm (q,J.1))=G A := by
    rw [c30rTod5_writing_a_time_height_includes_exactly_one_actual_stationary_translation]
    exact (c30rTrueSourceScalarFlow D Q p A inside q s).2
  have zero (i : Ix4) : actualGraphVerticalFrozenJetTimeSource G i J=0 := by
    have const :
        (fun t : ℝ=>actualGraphVerticalFrozenJetFlux G i (J.1,t,J.2.2))=
        (fun _ : ℝ=>actualGraphVerticalFrozenJetFlux G i (J.1,0,J.2.2)) := by
      funext t
      simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,chartVolumeDensity,
        stationaryGraphNormalCoord,stationaryGraphPressure,same t]
      rfl
    rw [actualGraphVerticalFrozenJetTimeSource,const]
    exact congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1)
      (hasFDerivAt_const (c:=actualGraphVerticalFrozenJetFlux G i (J.1,0,J.2.2)) J.2.1).fderiv
  change actualGraphVerticalOriginalLowerSource G J=0
  simp only [actualGraphVerticalOriginalLowerSource,zero,zero_mul,Finset.sum_const_zero,sub_zero]

/-- The output classical jet equation of a smooth R11 patch in the
true stationary product is exactly the limiting spatial flux law used
by the first-jet C30R exhaustion. No control of second derivatives of
the sequence of original approximating heights is used in this
conversion. -/
theorem c30rTod5_the_actual_R11_classical_limit_jet_reads_its_true_original_stationary_spatial_flux
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (w : SpaceModel→ℝ) (x : SpaceModel)
    (inside : c30rInsideSource H p (actualAxisRepack.symm (0,x)))
    (wS : ContDiffAt ℝ 2 w x)
    (smooth : let G := c30rGSharpFromOriginal D Q p s
      ∀ i : Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i)
        (actualGraphFullJetDisplay w x))
    (law : let G := c30rGSharpFromOriginal D Q p s
      actualGraphTiltedWrittenJetResidual (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ)
        (actualGraphVerticalOriginalLowerSource G)
        (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0) :
    (∑ i : Ix3,fderiv ℝ (c30rPulledSpatialFlux (c30rGSharpFromOriginal D Q p s) w i) x (endUnitAxis i))=0 := by
  let G := c30rGSharpFromOriginal D Q p s
  let L := actualGraphVerticalOriginalLowerSource G
  let F := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
  have Fp : ∀ i,F i∘actualGraphFullJetDisplay w=c30rPulledSpatialFlux G w i := by
    intro i
    funext y
    change F i (actualGraphFullJetDisplay w y)=c30rPulledSpatialFlux G w i y
    rw [show F i (actualGraphFullJetDisplay w y)=actualGraphVerticalPhysicalFlux G
      (actualGraphVerticalPhysicalSlope w) i.succ (w y,y) from
      (actualGraph_frozen_jet_flux_same_true_regraph_slope G w i.succ y (w y)).symm]
    have slope : actualGraphVerticalPhysicalSlope w=c30rHeightSlope w := by
      funext z k
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack z).2 k
    rw [slope]
    rfl
  have E := actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
    F L w x (wS.differentiableAt (by decide)) ((wS.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide))
    (fun i=>smooth i.succ)
  have w0 : L (actualGraphFullJetDisplay w x)=0 :=
    c30rTod5_the_actual_raw_sharp_field_has_zero_native_frozen_time_source_in_its_own_product
      D Q p s (actualGraphFullJetDisplay w x) inside
  rw [show actualGraphTiltedWrittenJetResidual F L (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0 from law,
    w0,sub_zero] at E
  simp only [Fp,chartDirectional] at E
  exact E.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_R11_classical_limit_jet_reads_its_true_original_stationary_spatial_flux
