import C30RSeatEndsTheOriginalFarEndOrientationAndTheTenActualADMClockReadingsRescaleOnOneIdenticalPhysicalDomainBeforeTheOuterSharpFamilyR2
import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets
import integration_tod3.RestActualOriginalHarmonicBChart
import C30RSeat03ErnstTail

/-! The written exterior is the old ADM chart, *on* the same physical points;
neither a second solution of the harmonic problem nor another choice of potentials
is used. The lapse normalization is at infinity, not a change of the old metric. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
set_option autoImplicit false

theorem the_same_uncut_harmonic_exterior_sells_the_actual_unit_stationary_axis_the_full_native_metric_and_its_literal_canonical_complex_potential_at_all_times
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (Q:ActualNormalizedErnstPotentials H) (o:D.orientation=Q.o)
    (da:D.electric=Q.a) (db:D.magnetic=Q.b) (dt:D.twist=Q.ψ) :
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let C:=D.A.toPhysicalChart
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ∃ Q':ActualNormalizedErnstPotentials H', Q'.a=(fun z=>α*D.electric z) ∧
      Q'.b=(fun z=>α*D.magnetic z) ∧ Q'.ψ=(fun z=>α^2*D.twist z) ∧
      Q'.x₀=Q.x₀ ∧ Q'.p₀.val=Q.p₀.val ∧
      ∃R₀≥D.productRadius,∃e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={x|R₀<‖x‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀z:SpaceTimeModel,max R₀ D.cutRadius<‖restActualGraphProjection z‖→
        let write:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product e α w).val
        let x:=restActualGraphProjection z
        let base:=restTimeWrittenSlice τ x
        let p:=write z
        let L:SpaceTimeModel→L[ℝ]TVec p:=mfderiv NativeSpaceTimeModel STModel write z
        L (eAxis 0)=H'.T p ∧ (∀i j:Ix4,H'.g p (L (eAxis i)) (L (eAxis j))=C.metric base i j) ∧
        Q'.a p=C.electric base ∧ Q'.b p=C.magnetic base ∧
        Q'.ψ p=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart base ∧
        (1-actualPhysicalErnst H' Q'.a Q'.b Q'.ψ p)/2=c30rOriginalPhysicalU H τ D x := by
  letI: ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' C
  obtain ⟨Q',xx,pp,_orient,a,b,tw,_g,_f,_t,_region,_end⟩:=
    the_actual_unchanged_exterior_has_a_canonical_unit_ADM_clock_gauge_with_the_literal_three_original_potential_weights H D Q o da db dt
  obtain ⟨R₀,rp,e,target,fw,bw,cut⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  refine ⟨Q',a,b,tw,xx,pp,R₀,rp,e,target,fw,bw,?_⟩
  intro z hz write x base p L
  let R:=max R₀ D.cutRadius
  have hx:R<‖x‖:=hz
  have xt:x∈e.target:=by rw [target];exact (le_max_left _ _).trans_lt hx
  have re:D.productRadius≤R:=rp.trans (le_max_left _ _)
  let C₀:=(restMassActualSameOriginalWholeStationaryShear H τ D R (le_max_right _ _)).toPhysicalChart
  have y (v:ℝ):restTimeWrittenSlice v x∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice v x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have ztime:restTimeWrittenSlice (z 0) x=z:=by
    change restTimeWrittenSlice (z 0) (restActualGraphProjection z)=z
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,rest_mass_actual_written_time_and_space_reconstitute_same_point]
  have read:=rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R (le_max_right _ _) re e cut bw
    ⟨xt,ztime ▸ y (z 0)⟩
  have st:=rest_actual_graph_original_metric_constant_along_true_time_fiber C₀ x (z 0) τ (fun v _=>y v)
  rw [ztime] at st
  have met:restMassActualNativeSpacetimeTensorPull write H.g z=C.metric base:=read.trans st.symm
  have axis:L (eAxis 0)=H'.T p:=actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector H D e z xt bw
  have slots(i j:Ix4): H'.g p (L (eAxis i)) (L (eAxis j))=C.metric base i j :=
    congrArg (fun X:FourMatrix=>X i j) met
  let p₀:=D.product (0,e.symm x)
  let t:=α*z 0
  let rad:=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
  have at0:p₀.val=rad base:=cut x xt
  have move:p=H.flow.eval t p₀.val:=D.flow t (e.symm x)
  obtain ⟨_domain,far,_floor,_labels⟩:=D.simultaneousCut x (re.trans_lt hx)
  have el:C.electric base=α*D.electric (rad base):=by
    change D.A.toPhysicalChart.electric base=_
    rw [D.A.physical_chart_is_literal.2.2.1,D.preElectric]
    exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H D.electric
      (fun z hz s=>(D.potentialsStationary z hz s).1) D.a D.a0 D.m D.A.inverseChart base far
  have mg:C.magnetic base=α*D.magnetic (rad base):=by
    change D.A.toPhysicalChart.magnetic base=_
    rw [D.A.physical_chart_is_literal.2.2.2.1,D.preMagnetic]
    exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H D.magnetic
      (fun z hz s=>(D.potentialsStationary z hz s).2) D.a D.a0 D.m D.A.inverseChart base far
  have ae:Q'.a p=C.electric base:=by
    rw [a];change α*D.electric p=_;rw [move,(D.potentialsStationary p₀.val p₀.property t).1,at0];exact el.symm
  have bm:Q'.b p=C.magnetic base:=by
    rw [b];change α*D.magnetic p=_;rw [move,(D.potentialsStationary p₀.val p₀.property t).2,at0];exact mg.symm
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  have tt:Q'.ψ p=ψ base:=by
    rw [tw];change α^2*D.twist p=_;rw [move,D.twistStationary p₀.val p₀.property t,at0];rfl
  have fg:H'.g p (H'.T p) (H'.T p)=C.metric base 0 0:=axis ▸ slots 0 0
  refine ⟨axis,slots,ae,bm,tt,?_⟩
  have e0:actualPhysicalErnst H' Q'.a Q'.b Q'.ψ p=C.ernst ψ base:=by
    apply Complex.ext <;> simp [actualPhysicalErnst,RestActualStationaryChart.ernst,fg,ae,bm,tt] <;> simp [pow_two,Complex.mul_re,Complex.mul_im]
  rw [e0];rfl

#print axioms the_same_uncut_harmonic_exterior_sells_the_actual_unit_stationary_axis_the_full_native_metric_and_its_literal_canonical_complex_potential_at_all_times
end
end EMClassification.C30RSeatEnds
