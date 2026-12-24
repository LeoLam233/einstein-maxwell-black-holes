import TOD2_FORWARD_ACTUAL_ORIGINAL_HARMONIC_REGISTRATION_FOR_ANY_MATCHED_STATIONARY_CARTESIAN_GAUGE_M17
import TOD2_FORWARD_KN_ACTUAL_OPTICAL_GRAM_OF_ANY_TRUE_STATIONARY_FOUR_CHART_CANCELS_ALL_CLOCK_JETS_M19
import TOD2_FORWARD_KN_ACTUAL_NATIVE_CARTESIAN_CHART_CONJUGATES_FLOW_AND_READS_FORWARD_AND_BACKWARD_METRIC_COLUMNS_M20
import integration_tod3.RecoveryActualMatchingMPChartGivesNativeSameProductGram

/-! The metric of the actual original harmonic orbit is exactly
the pullback of the full nonflat KN optical metric in global Cartesian
coordinates, not the Euclidean metric. This uses the same true
stationary product, generator, and original smooth physical chart. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod3.StationaryRicci Tod3.ChartCovariance Tod4 Tod3.RestHarmonic MPCenters ConverseGlue Tod3.SpinClifford Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_native_product_optical_metric_is_the_exact_same_original_pullback_of_the_KN_optical_metric
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:Parameters) (α:ℝ) (C:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen P:Set SpaceTimeModel))
    (flow:∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (met:∀x∈H.outside,∀u v:SpaceTimeModel,let K:=mfderiv STModel STModel C.toFun x
      H.g x u v=chartB (knActualCompactWrittenMetric P) (C.toFun x) (K u) (K v))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let Y := actualMatchedCartesianSpatialDevelopment H τ D C ∘ e.symm
    let c := D.a⁻¹/α
    let g := restMassActualNativeSpacetimeTensorPull (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
    ContDiffOn ℝ ∞ Y e.target ∧ ∀ y∈e.target,∀ i j:Ix3,
      restActualPhysicalOrbitMetric g (restTimeWrittenSlice τ y) i j=
        c^2*((actualNativeSpatialJacobian Y y).transpose*knActualCartesianOpticalOrbitMetric P (Y y)*actualNativeSpatialJacobian Y y) i j := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro ei
  let Y := actualMatchedCartesianSpatialDevelopment H τ D C ∘ e.symm
  let c := D.a⁻¹/α
  let W := restMassActualProductChartRead D.product e D.a⁻¹
  let s := fun z=>(W z).val
  let f := C.toFun ∘ s
  let V := restActualGraphProjection ⁻¹' e.target
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  let h := restTimeWrittenSlice τ
  let π := actualSingleCoulombSpatialProjection
  have sl : ContDiff ℝ ∞ h := contDiff_const.add restSpatialToSpaceTime.contDiff
  have inside (y : SpaceModel) (hy : y∈e.target) : h y∈V := by
    change restActualGraphProjection (restTimeWrittenSlice τ y)∈e.target
    rwa [rest_actual_graph_projection_slice]
  have Vo : IsOpen V := e.open_target.preimage restActualGraphProjection.continuous
  have sm : ContMDiffOn NativeSpaceTimeModel STModel ∞ s V :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ei)
  have fm : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.mp (C.smooth.comp sm (fun z _=>(W z).property))
  have eq (z : SpaceTimeModel) : π (f z)=Y (restActualGraphProjection z) := by
    have p := actual_same_stationary_Cartesian_chart_reads_developed_orbit H τ D α C flow (W z)
    change π (f z)=actualMatchedCartesianSpatialDevelopment H τ D C (H.actualOrbitProjection (W z)) at p
    rw [show H.actualOrbitProjection (W z)=e.symm (restActualGraphProjection z) from D.orbit _ _] at p
    exact p
  have eqy : Y=π ∘ f ∘ h := by
    funext y
    exact (rest_actual_graph_projection_slice τ y ▸ eq (h y)).symm
  have yc : ContDiffOn ℝ ∞ Y e.target := by
    rw [eqy]
    exact π.contDiff.comp_contDiffOn (fm.comp sl.contDiffOn inside)
  refine ⟨yc,?_⟩
  intro y hy i j
  let z := h y
  have zv : z∈V := inside y hy
  have fd : DifferentiableAt ℝ f z := (fm.contDiffAt (Vo.mem_nhds zv)).differentiableAt (by simp)
  let L := fun a:Ix4=>fderiv ℝ f z (eAxis a)
  let l := fun t:ℝ=>z+t • eAxis 0
  have ld : HasDerivAt l (eAxis 0) 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).const_add z)
  have fd₀ : HasDerivAt (f ∘ l) (L 0) 0 :=
    fd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ld (by simp [l])
  have line : f ∘ l=fun t:ℝ=>f z+t • (c • eAxis 0) := by
    funext t
    change C.toFun ((restMassActualProductChartRead D.product e D.a⁻¹ (z+t • eAxis 0)).val)=_
    rw [rest_mass_actual_product_chart_translation_is_original_flow D.product e D.a⁻¹ D.flow,
      flow _ (W z).property]
    change f z+((D.a⁻¹*t)/α) • eAxis 0=f z+t • (c • eAxis 0)
    rw [smul_smul]
    congr 2
    unfold c
    ring
  have rd : HasDerivAt (fun t:ℝ=>f z+t • (c • eAxis 0)) (c • eAxis 0) 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (c • eAxis 0)).const_add (f z))
  have time : L 0=c • eAxis 0 := fd₀.unique (line.symm ▸ rd)
  have dY : fderiv ℝ Y y=π.comp ((fderiv ℝ f z).comp restSpatialToSpaceTime) := by
    rw [eqy]
    exact (π.hasFDerivAt.comp y (fd.hasFDerivAt.comp y (rest_time_written_slice_hasFDerivAt τ y))).fderiv
  have J (a b : Ix3) : actualNativeSpatialJacobian Y y a b=L b.succ a.succ := by
    rw [actualNativeSpatialJacobian,actual_spatial_transfer_axis,dY]
    simp only [ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]
    rfl
  have ds := ((sm z zv).contMDiffAt (Vo.mem_nhds zv)).mdifferentiableAt (by simp)
  have dc := ((C.smooth _ (W z).property).contMDiffAt (H.actualOutside_isOpen.mem_nhds (W z).property)).mdifferentiableAt (by simp)
  have n (a : Ix4) : L a=mfderiv STModel STModel C.toFun (s z)
      (mfderiv NativeSpaceTimeModel STModel s z (eAxis a)) := by
    unfold L f
    rw [←mfderiv_eq_fderiv,mfderiv_comp z dc ds]
    rfl
  have gg (a b:Ix4):g z a b=chartB (knActualCompactWrittenMetric P) (f z) (L a) (L b):=by
    rw [n,n]
    exact met _ (W z).property _ _
  have loc:spatialOf (f z)=Y y:=(eq z).trans (congrArg Y (rest_actual_graph_projection_slice τ y))
  have cancel:=kn_actual_full_native_shifted_Cartesian_optical_tensor_transforms_by_the_real_spatial_Gram P (f z) L c time i j
  let A:=actualNativeSpatialJacobian Y y
  let B:=knActualCartesianOpticalOrbitMetric P (Y y)
  have mat:((A.transpose*B*A) i j)=∑a:Ix3,∑b:Ix3,A a i*B a b*A b j:=by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  change -(g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ=c^2*((A.transpose*B*A) i j)
  rw [mat]
  change _=c^2*∑a:Ix3,∑b:Ix3,actualNativeSpatialJacobian Y y a i*knActualCartesianOpticalOrbitMetric P (Y y) a b*
    actualNativeSpatialJacobian Y y b j
  simp only [gg,J]
  change _=c^2*∑a:Ix3,∑b:Ix3,L i.succ a.succ*knActualCartesianOpticalOrbitMetric P (Y y) a b*L j.succ b.succ
  rw [←loc]
  exact cancel

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_product_optical_metric_is_the_exact_same_original_pullback_of_the_KN_optical_metric
