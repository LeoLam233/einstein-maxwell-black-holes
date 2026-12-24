import TOD2_FORWARD_KN_ACTUAL_ONE_COMMON_NATIVE_CHART_RETAINS_HODGE_HARMONIC_FLOW_AND_ENTIRE_FORWARD_METRIC_M20
import TOD2_FORWARD_KN_ACTUAL_GENUINE_ORIGINAL_HARMONIC_PRODUCT_HAS_EXACT_NONFLAT_KN_OPTICAL_GRAM_M20
import TOD2_FORWARD_KN_ACTUAL_MODEL_BL_RADIUS_DOMINATES_THE_SAME_TRUE_ADM_HARMONIC_RADIUS_M18
import integration_tod3.RecoveryActualGenuineMatchingMPHasMarkedOriginalADMEndNormalForm

/-! Registration, the source ADM optical tensor and radial comparison
now concern one and the same actually matched KN map Y in one original
harmonic chart; a second asymptotic identification is never assumed. -/
namespace EMClassification.KNParameters
open Set Filter Function Topology KNConverse ConverseGlue MPCenters Tod3.SpinClifford Tod3.RestHarmonic Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_one_native_exterior_chart_and_one_physical_dual_retain_the_source_ADM_radial_and_optical_registration
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    ∃(C:ActualKNForwardMatchedPair H p α θ) (F:ChartDiffeo H.outside (U:Set E)) (B:MetricField M)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (R S₀ c:ℝ),
      ActualDualOn H.outside H.g H.F B ∧
      (∀z:U,let u:=F.invFun z.val
        let J:=mfderiv STModel STModel F.invFun z.val
        ∀v w:E,H.g u (J v) (J w)=chartB (knActualCompactWrittenMetric P) z.val v w ∧
          H.F u (J v) (J w)=chartB (knActualCartesianWrittenFaraday P (p.electric*Real.cos θ) (p.electric*Real.sin θ)) z.val v w ∧
          B u (J v) (J w)=chartB (knActualCartesianWrittenFaraday P (-(p.electric*Real.sin θ)) (p.electric*Real.cos θ)) z.val v w) ∧
      e.target={y|R<‖y‖} ∧ 0<c ∧
      let Y:=actualMatchedCartesianSpatialDevelopment H τ D F∘e.symm
      ContDiffOn ℝ ∞ Y e.target ∧
      ∀y:SpaceModel,S₀<‖y‖→
        let x:=restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y
        actualSingleCoulombSpatialProjection (F.toFun (H.selectedEnd.ι x))=Y y ∧
        (C.toFun (H.selectedEnd.ι x)).2.1=‖Y y‖+P.M ∧ c*‖y‖≤‖Y y‖ ∧
        (actualNativeSpatialJacobian Y y).transpose*knActualCartesianOpticalOrbitMetric P (Y y)*actualNativeSpatialJacobian Y y=
          actualRecoveryOriginalOrbitGamma D y := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro P U
  obtain ⟨C,_⟩:=p.kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape H α θ m
  obtain ⟨c,c0,T,tgt⟩:=p.kn_actual_same_original_raw_ADM_and_matched_BL_radius_have_a_uniform_positive_linear_lower_comparison H τ D α θ m.2.1 C
  obtain ⟨F,B,dual,rad,fields⟩:=p.kn_actual_any_original_Kerr_Newman_match_has_one_physical_dual_with_the_same_rotated_charges H α θ C
  obtain ⟨flow,metric⟩:=p.kn_actual_preserve_the_original_Hodge_matching_chart_when_recovering_its_stationary_flow_and_forward_metric H α m.2.1.1.ne' F
    (fun z=>⟨(fields z).1,fun v w=>((fields z).2 v w).1⟩)
  obtain ⟨R,_,e,tar,_,ei,cut⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  let Y:=actualMatchedCartesianSpatialDevelopment H τ D F∘e.symm
  let s:=fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  let K:=max D.cutRadius (max D.productRadius (max T R))
  have kD:D.cutRadius≤K:=le_max_left _ _
  have kP:D.productRadius≤K:=(le_max_left _ _).trans (le_max_right _ _)
  have kR:R≤K:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have kT:T≤K:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have eq:=rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D K kD kP e cut ei
  obtain ⟨yc,GG⟩:=kn_actual_native_product_optical_metric_is_the_exact_same_original_pullback_of_the_KN_optical_metric H τ D P α F flow metric e ei
  have aa:=actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock H τ D α m.2.1
  have one:D.a⁻¹/α=1:=by rw [←aa,div_self m.2.1.1.ne']
  refine ⟨C,F,B,e,R,K,c,dual,fun z v w=>(fields z).2 v w,tar,c0,yc,?_⟩
  intro y hy x
  have yt:y∈e.target:=by rw [tar];exact kR.trans_lt hy
  let z:=restTimeWrittenSlice τ y
  have mm:=D.simultaneousCut y (kP.trans_lt hy)
  have old:x=(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm (D.A.inverseChart z))).2:=
    rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ y
  let k:H.FarLabel:=⟨x,old.symm ▸ mm.2.1⟩
  have point:=mm.2.2.2 k old
  have pos:(D.product (0,e.symm y)).val=(D.product (0,H.actualTailQuotient k)).val:=(cut _ yt).trans point.symm
  have q:e.symm y=H.actualTailQuotient k:=congrArg Prod.snd (D.product.injective (Subtype.ext pos))
  have left:=actual_same_stationary_Cartesian_chart_reads_developed_orbit H τ D α F flow (H.actualTailCut k).val
  rw [H.actualTailCut_val] at left
  have eqY:actualSingleCoulombSpatialProjection (F.toFun (H.selectedEnd.ι x))=Y y:=by
    change _=actualMatchedCartesianSpatialDevelopment H τ D F (e.symm y)
    rw [q]
    exact left
  have out:H.selectedEnd.ι x∈H.outside:=by
    change H.selectedEnd.ι k.val∈H.outside
    rw [←H.actualTailCut_val k];exact (H.actualTailCut k).val.property
  have eqR:(C.toFun (H.selectedEnd.ι x)).2.1=‖Y y‖+P.M:=(rad _ out).trans
    (congrArg (fun t:SpaceModel=>‖t‖+P.M) eqY)
  have lo:=tgt y (kT.trans_lt hy)
  change c*‖y‖≤(C.toFun (H.selectedEnd.ι x)).2.1-P.M at lo
  rw [eqR,add_sub_cancel_right] at lo
  refine ⟨eqY,eqR,lo,?_⟩
  have zv:z∈restActualGraphProjection ⁻¹' e.target ∩ normActualRestPhysicalFarCoordinates K:=by
    refine ⟨?_,?_⟩
    · change restActualGraphProjection (restTimeWrittenSlice τ y)∈e.target
      rwa [rest_actual_graph_projection_slice]
    · change K<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ y)‖
      rwa [rest_mass_actual_harmonic_slice_density_projection]
  have ge:g z=D.A.toPhysicalChart.metric z:=eq zv
  ext i j
  have h:=GG y yt i j
  change restActualPhysicalOrbitMetric g z i j=(D.a⁻¹/α)^2*((actualNativeSpatialJacobian Y y).transpose*
    knActualCartesianOpticalOrbitMetric P (Y y)*actualNativeSpatialJacobian Y y) i j at h
  rw [one,one_pow,one_mul] at h
  rw [←h]
  change -(g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ=_
  rw [ge]
  rfl

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_one_native_exterior_chart_and_one_physical_dual_retain_the_source_ADM_radial_and_optical_registration
