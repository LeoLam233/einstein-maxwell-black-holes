import integration_tod3.RecoveryActualADMTimeScaleIsUniquePublishedStationaryNormalization
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear

/-! Original normalized MP end developing marking, intrinsic to a
single genuine matching physical chart (up to one orthogonal map).
No Gram relation, asymptotic estimate, cut registration or clock
normalization is assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_genuine_matching_MP_has_marked_original_ADM_end_normal_form
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {k : ℕ} (P : MPCenters k) (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P))
    (m : MatchesMPInAt H P α θ C) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R≥D.productRadius,∃ e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      let Y := actualRecoveryMatchingMPSpatialDevelopment H τ D C ∘ e.symm
      ∃ (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (S B L Rraw : ℝ),
        0≤B ∧ 0≤L ∧ α=D.a⁻¹ ∧ ContDiffOn ℝ ∞ Y e.target ∧
        (∀ y,S≤‖y‖→(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=actualRecoveryOriginalOrbitGamma D y ∧
          0<(actualNativeSpatialJacobian (fun w=>A.symm (Y w)) y).det ∧
          ‖fderiv ℝ (fun w=>A.symm (Y w)) y-ContinuousLinearMap.id ℝ SpaceModel‖≤B*‖y‖^(-(3/2):ℝ) ∧
          ‖A.symm (Y y)-y‖≤L) ∧
        ∀ x:SpaceModel,Rraw<‖x‖→
          let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u x
          S≤‖G‖ ∧ actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))=Y G := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨R,lb,e,tar,_,ei,cut⟩ := rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  let Y := actualRecoveryMatchingMPSpatialDevelopment H τ D C ∘ e.symm
  let s := fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  let K := max D.cutRadius (max D.productRadius R)
  have kD : D.cutRadius≤K := le_max_left _ _
  have kP : D.productRadius≤K := (le_max_left _ _).trans (le_max_right _ _)
  have kR : R≤K := (le_max_right _ _).trans (le_max_right _ _)
  have eq := rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D K kD kP e cut ei
  obtain ⟨yc,G⟩ := actual_recovery_matching_MP_chart_product_spatial_Gram H τ D P α θ C m e ei
  have aa := actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock H τ D α m.1
  have unit : D.a⁻¹/α=1 := by rw [←aa,div_self m.1.1.ne']
  have gram (y : SpaceModel) (hy : K<‖y‖) :
      (actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=actualRecoveryOriginalOrbitGamma D y := by
    let z := restTimeWrittenSlice τ y
    have yt : y∈e.target := by rw [tar];exact kR.trans_lt hy
    have zv : z∈restActualGraphProjection ⁻¹' e.target ∩ normActualRestPhysicalFarCoordinates K := by
      refine ⟨?_,?_⟩
      · change restActualGraphProjection (restTimeWrittenSlice τ y)∈e.target
        rwa [rest_actual_graph_projection_slice]
      · change K<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ y)‖
        rwa [rest_mass_actual_harmonic_slice_density_projection]
    have ge : g z=D.A.toPhysicalChart.metric z := eq zv
    ext i j
    have h := G y yt i j
    change restActualPhysicalOrbitMetric g z i j=(D.a⁻¹/α)^2*((actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y) i j at h
    rw [unit,one_pow,one_mul] at h
    rw [←h]
    change -(g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ=_
    rw [ge]
    rfl
  have yz : ContDiffOn ℝ 2 Y {y|K<‖y‖} := (yc.of_le (by norm_num)).mono (fun y hy=>by rw [tar];exact kR.trans_lt hy)
  obtain ⟨A,S₀,B,L,B0,L0,a⟩ := actual_recovery_original_ADM_orbit_Gram_normalizes_same_development H τ D Y K yz gram
  let S₁ := max S₀ (K+1)
  have κ : K<S₁ := (lt_add_one K).trans_le (le_max_right _ _)
  let b := ‖normOriginalRestHarmonicSpatialDisplacement D.u 0‖
  let v := 1-(p:ℝ)
  have v0 : 0<v := sub_pos.mpr (show (p:ℝ)<1 from p1)
  refine ⟨R,lb,e,tar,ei,A,S₁,B,L,max H.R ((S₁+b)/v),B0,L0,aa,yc,?_,?_⟩
  · intro y hy
    exact ⟨gram y (κ.trans_le hy),a y ((le_max_left _ _).trans hy)⟩
  · intro x hx
    let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
    let k : H.FarLabel := ⟨x,(le_max_left _ _).trans_lt hx⟩
    have big : S₁+b<v*‖x‖ := by rw [mul_comm];exact (div_lt_iff₀ v0).mp ((le_max_right _ _).trans_lt hx)
    have low := actual_recovery_solved_harmonic_forward_coercive_on_original_radius D.m D.u p p1 lip x
    change v*‖x‖-b≤‖G x‖ at low
    have hxG : S₁<‖G x‖ := by linarith only [low,big]
    have yt : G x∈e.target := by rw [tar];exact kR.trans_lt (κ.trans hxG)
    have mm := D.simultaneousCut (G x) (kP.trans_lt (κ.trans hxG))
    have ix := (rest_mass_actual_original_and_harmonic_spatial_maps_both_exact D.a D.a0 D.m D.u D.A.inverseChart D.left D.right τ).1 x
    have old := rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ (G x)
    have point := mm.2.2.2 k (ix.symm.trans old)
    have pos : (D.product (0,e.symm (G x))).val=(D.product (0,H.actualTailQuotient k)).val := (cut _ yt).trans point.symm
    have q : e.symm (G x)=H.actualTailQuotient k := congrArg Prod.snd (D.product.injective (Subtype.ext pos))
    have left := actual_recovery_actual_matching_MP_chart_reads_developed_orbit H τ D P α θ C m (H.actualTailCut k).val
    rw [H.actualTailCut_val] at left
    refine ⟨hxG.le,?_⟩
    change _=actualRecoveryMatchingMPSpatialDevelopment H τ D C (e.symm (G x))
    rw [q]
    exact left

#print axioms actual_recovery_genuine_matching_MP_has_marked_original_ADM_end_normal_form
end
end EMClassification.Tod3.Recovery