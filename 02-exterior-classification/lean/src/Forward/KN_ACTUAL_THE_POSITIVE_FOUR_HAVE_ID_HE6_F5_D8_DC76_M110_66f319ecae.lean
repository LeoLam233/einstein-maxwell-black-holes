import integration_tod3.RestActualNativeSectionSignLocal
import integration_tod3.RestActualNativeSectionFrameRank
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_SPACETIME_AND_TWO_GENUINE_SECTIONS_BUILD_ONE_HODGE_POSITIVE_PHYSICAL_METRIC_ATLAS_AT_ALL_ORBIT_POINTS_WITH_THE_SAME_CLOCK_ON_EVERY_CHART_M89
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_true_Hodge_positive_stationary_product_chart_orients_the_genuine_original_zero_section_positively_even_when_the_selected_ADM_Killing_clock_is_positively_retimed
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (κ:SpaceModel→M) (x:SpaceModel)
    (hx:κ x∈H.outside) (α:ℝ) (ap:0<α) (f:E→E):
    let p:=κ x
    let χ:=extChartAt STModel p
    let y:=restTimeWrittenSlice 0 x
    let J:=actualChartJacobian f y
    DifferentiableAt ℝ f y → (χ∘κ)=ᶠ[𝓝 x](f∘restTimeWrittenSlice 0) →
    fderiv ℝ f y (eAxis 0)=α • writtenGenerator H.flow p (f y) →
    0<o.sign p (f y)*J.det →
    J.det=α*(restMassActualNativeSectionAmbientFrame H κ p x).det ∧
      restMassActualNativeSectionPointSign H o κ x=1:=by
  intro p χ y J fd read time pos
  let A:=restMassActualNativeSectionAmbientFrame H κ p x
  let d:Ix4→ℝ:=Fin.cases α (fun _:Ix3=>(1:ℝ))
  have val:χ p=f y:=read.self_of_nhds
  have ds:fderiv ℝ (χ∘κ) x=(fderiv ℝ f y).comp restSpatialToSpaceTime:=
    ((fd.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt 0 x)).congr_of_eventuallyEq read).fderiv
  have col:J=A*Matrix.diagonal d:=by
    ext a j
    rw [Matrix.mul_diagonal]
    rw [show J a j=fderiv ℝ f y (eAxis j) a from actual_axis_jacobian f y fd a j]
    refine Fin.cases ?_ (fun i=>?_) j
    · change fderiv ℝ f y (eAxis 0) a=writtenGenerator H.flow p (χ p) a*α
      rw [time,←val]
      change α*writtenGenerator H.flow p (χ p) a=_
      ring
    · change fderiv ℝ f y (eAxis i.succ) a=fderiv ℝ (χ∘κ) x (endUnitAxis i) a*1
      rw [ds,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes,mul_one]
  have price:J.det=α*A.det:=by
    rw [col,Matrix.det_mul,Matrix.det_diagonal]
    have w:(∏i:Ix4,d i)=α:=by simp [Fin.prod_univ_succ,d]
    rw [w,mul_comm]
  refine ⟨price,?_⟩
  have own:χ.symm (χ p)∈H.outside:=by rw [χ.left_inv (show p∈χ.source from mem_extChartAt_source p)];exact hx
  have st:0<o.sign p (χ p)*(α*A.det):=by rw [val,←price];exact pos
  change o.sign p (χ p)*restMassActualDetOrientation A.det=1
  rcases o.sign_unit p _ (χ.map_source (show p∈χ.source from mem_extChartAt_source p)) own with h|h
  · rw [h,one_mul] at st ⊢
    have plus:0<A.det:=(mul_pos_iff_of_pos_left ap).mp st
    rw [restMassActualDetOrientation,abs_of_pos plus,div_self plus.ne']
  · rw [h] at st ⊢
    have neg:A.det<0:=by
      by_contra hn
      have nn:0≤A.det:=le_of_not_gt hn
      have zz:=mul_nonneg ap.le nn
      linarith only [zz,st]
    rw [restMassActualDetOrientation,abs_of_neg neg]
    field_simp [neg.ne]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_Hodge_positive_stationary_product_chart_orients_the_genuine_original_zero_section_positively_even_when_the_selected_ADM_Killing_clock_is_positively_retimed
