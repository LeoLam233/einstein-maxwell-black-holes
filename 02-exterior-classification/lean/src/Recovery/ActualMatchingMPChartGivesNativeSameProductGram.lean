import integration_tod3.RecoveryActualOriginalMPOpticalBlockCancelsClockAndPotential
import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

/-! For the *same* stationary physical product and the actual MP match,
the time(column) of the composed map is fixed and its Euclidean part
is the derivative of the actual quotient marking. Thus its spacetime
optical block is a scaled Gram of that exact spatial map. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_matching_MP_chart_product_spatial_Gram
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k : ℕ} (P : MPCenters k) (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P))
    (m : MatchesMPInAt H P α θ C) (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let Y := actualRecoveryMatchingMPSpatialDevelopment H τ D C ∘ e.symm
    let c := D.a⁻¹/α
    let g := restMassActualNativeSpacetimeTensorPull (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
    ContDiffOn ℝ ∞ Y e.target ∧ ∀ y∈e.target,∀ i j:Ix3,
      restActualPhysicalOrbitMetric g (restTimeWrittenSlice τ y) i j=
        c^2*((actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y) i j := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro ei
  let Y := actualRecoveryMatchingMPSpatialDevelopment H τ D C ∘ e.symm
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
    have p := actual_recovery_actual_matching_MP_chart_reads_developed_orbit H τ D P α θ C m (W z)
    change π (f z)=actualRecoveryMatchingMPSpatialDevelopment H τ D C (H.actualOrbitProjection (W z)) at p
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
      actual_recovery_matching_MP_full_affine_original_stationary_flow H P α θ C m _ (W z).property]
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
  have gg (a b : Ix4) : g z a b=matrixBilinear (MPmatrix P false (f z)) (L a) (L b) := by
    rw [n,n]
    exact (m.2 (s z) (W z).property).2.1 _ _
  have cancel := actual_recovery_genuine_MP_optical_Gram_cancels_nonconstant_clock P (f z)
    (C.mapsTo (W z).property) L c time i j
  change -(g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ=c^2*((actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y) i j
  simp only [gg,Matrix.mul_apply,Matrix.transpose_apply,J]
  exact cancel

#print axioms actual_recovery_matching_MP_chart_product_spatial_Gram
end
end EMClassification.Tod3.Recovery