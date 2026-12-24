import C30RTod5TheLiteralHarmonicStationaryTubeHasItsOwnInvertibleOriginalReadAndBothPhysicalClockCovectorsR5
import C30RSeatEndsTheActualUnitStationaryRestAxisIdentifiesTheFourDimensionalCanonicalErnstMetricWithTheNormalizedHarmonicMatrixOnTheOriginalTensorItselfR4
import C30RSeatEndsTheOneGenuineCofinalHarmonicChartReadsTheIdenticalCanonicalUnitKillingFieldAndAllThreeNormalizedOriginalErnstPotentialsAtEveryRealTimeR2
import C30RTod5TheOneUncutHarmonicBookHasAUniformGenuineNormalizedFourMatrixOnEveryClosedPositiveErnstBand
import C30RTod5TheActualRawOuterSwitchKeepsItsLiteralHarmonicSignedPolarCongruenceAtEveryCanonicalParameterR2

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M V:Type*} [TopologicalSpace M] [TopologicalSpace V]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel V]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ V]
variable {H:ClassificationInput (M:=M) (S:=V)} {τ:ℝ}
local notation "Q" => C30RBase H
local notation "E" => SpaceTimeModel

set_option maxHeartbeats 0 in
/-- A frozen original harmonic source chart, not a new harmonic
choice for the retimed exterior. Its genuine zero-time event, exact
same original unit Killing derivative, metric and Ernst potential all
read the physical harmonic field book already used for its estimates. -/
theorem c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric
    (N:RestActualOriginalPhysicalEndReceipt H τ) (Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b) :
    let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    ∃ R≥max N.productRadius N.cutRadius,∀ x:SpaceModel,R<‖x‖→
      let z:=restTimeWrittenSlice 0 x
      let X:=fun w:E=>(restMassActualProductChartRead N.product k 1 w).val
      let p:=X z
      let D:=mfderiv STModel STModel X z
      let f:=physicalHarmonicEndFieldBook H τ N x
      D (eAxis 0)=H.T p ∧
      (∀i j, H.g p (D (eAxis i)) (D (eAxis j))=originalPhysicalAFBookMetric f i j) ∧
      (1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2=originalPhysicalAFBookU f := by
  intro inst
  letI : ChartedSpace SpaceModel Q := inst
  obtain ⟨r,rb,rp,rc,kt,ks,kS,kI,cut⟩:=AF
  let R:=max r 1
  refine ⟨R,(max_le rp rc).trans (le_max_left _ _),?_⟩
  intro x xR z X p L f
  have xr:r<‖x‖:=(le_max_left _ _).trans_lt xR
  have xp:0<‖x‖:=zero_lt_one.trans_le ((le_max_right _ _).trans xR.le)
  have xt:x∈k.target:=by rwa [kt]
  have sz:restActualGraphProjection z∈k.target:=by rwa [show z=restTimeWrittenSlice 0 x from rfl,rest_actual_graph_projection_slice]
  have nx:restActualGraphProjection z≠0:=by
    rw [show z=restTimeWrittenSlice 0 x from rfl,rest_actual_graph_projection_slice]
    exact norm_ne_zero_iff.mp xp.ne'
  let w:=restTimeWrittenSlice τ x
  let C:=N.A.toPhysicalChart
  let C₀:=(restMassActualSameOriginalWholeStationaryShear H τ N r rc).toPhysicalChart
  have far (t:ℝ):restTimeWrittenSlice t x∈normActualRestPhysicalFarCoordinates r:=by
    change r<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have Y:=rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ N r rc rp k cut kI ⟨sz,far 0⟩
  have st:=rest_actual_graph_original_metric_constant_along_true_time_fiber C₀ x 0 τ (fun t _=>far t)
  have met:restMassActualNativeSpacetimeTensorPull X H.g z=C.metric w:=by
    have Y' : restMassActualNativeSpacetimeTensorPull X H.g z=C₀.metric z := by
      simpa only [unit,inv_one,X,C₀] using Y
    exact Y'.trans st.symm
  have time:=c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors N k z sz nx kS kI
  have oldX:(fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val)=X:=by
    simp only [unit,inv_one,X]
  have e₀:actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0:=by
    rw [←actual_axisRepack_axis0,ContinuousLinearEquiv.symm_apply_apply]
  have leg:L (eAxis 0)=H.T p:=by
    let Y:=fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val
    have h : mfderiv STModel STModel Y z (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))) =
        N.a⁻¹ • H.T (Y z) := time.2.2.2.2.2.2
    have Yeq:Y=X:=oldX
    rw [Yeq,e₀,unit,inv_one,one_smul] at h
    exact h
  have cutPoint:p=restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart w:=by
    change (N.product ((1:ℝ)*z 0,k.symm (restActualGraphProjection z))).val=_
    rw [rest_actual_graph_projection_slice,(rest_time_written_slice_reads 0 x 0).1,mul_zero]
    exact cut x xt
  obtain ⟨_domain,hw,_floor,_labels⟩:=N.simultaneousCut x (rp.trans_lt xr)
  let rad:=restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart
  have el:C.electric w=N.electric p:=by
    have h:C.electric w=N.a⁻¹*N.electric (rad w):=by
      change N.A.toPhysicalChart.electric w=_
      rw [N.A.physical_chart_is_literal.2.2.1,N.preElectric]
      exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H N.electric
        (fun z hz s=>(N.potentialsStationary z hz s).1) N.a N.a0 N.m N.A.inverseChart w hw
    rw [h,unit,inv_one,one_mul,cutPoint]
  have mg:C.magnetic w=N.magnetic p:=by
    have h:C.magnetic w=N.a⁻¹*N.magnetic (rad w):=by
      change N.A.toPhysicalChart.magnetic w=_
      rw [N.A.physical_chart_is_literal.2.2.2.1,N.preMagnetic]
      exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H N.magnetic
        (fun z hz s=>(N.potentialsStationary z hz s).2) N.a N.a0 N.m N.A.inverseChart w hw
    rw [h,unit,inv_one,one_mul,cutPoint]
  let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
  have tw:ψ w=N.twist p:=by
    have t:ψ w=(N.a⁻¹)^2*N.twist (rad w):=rfl
    rw [t,unit,inv_one,one_pow,one_mul,cutPoint]
  obtain ⟨_,_,_,bookG,bookU⟩:=
    the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ N
  have eqMatrix : originalPhysicalAFBookMetric f=C.metric w := bookG x
  have slots (i j:Ix4):H.g p (L (eAxis i)) (L (eAxis j))=C.metric w i j :=
    congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) met
  refine ⟨leg,fun i j=>(slots i j).trans (congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) eqMatrix.symm),?_⟩
  have fg:H.g p (H.T p) (H.T p)=C.metric w 0 0:=leg ▸ slots 0 0
  have ae:Qe.a p=C.electric w:=qa ▸ el.symm
  have be:Qe.b p=C.magnetic w:=qb ▸ mg.symm
  have te:Qe.ψ p=ψ w:=qψ ▸ tw.symm
  have er:actualPhysicalErnst H Qe.a Qe.b Qe.ψ p=C.ernst ψ w:=by
    apply Complex.ext <;> simp [actualPhysicalErnst,RestActualStationaryChart.ernst,fg,ae,be,te] <;>
      simp [pow_two,Complex.mul_re,Complex.mul_im]
  rw [er,bookU x]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric
