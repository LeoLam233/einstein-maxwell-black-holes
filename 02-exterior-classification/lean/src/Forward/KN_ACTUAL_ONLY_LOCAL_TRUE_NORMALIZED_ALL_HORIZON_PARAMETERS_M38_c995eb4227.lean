import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ANGULAR_ELECTROVAC_IS_REINDEXED_ONLY_AFTER_ITS_TENSOR_EQUATIONS_ON_THE_REAL_POLAR_BASE_M38
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_ROUND_TRANSFORMED_METRIC_PRIMITIVE_AND_TWO_REAL_FIELDS_RECOVER_THE_FULL_DIMENSIONFUL_CLASSIFICATION_M33
import TOD2_FORWARD_KN_ACTUAL_THE_INVERSE_FOUR_CHART_AND_EVERY_TANGENT_JET_ARE_ORIGINAL_FLOW_SECTION_AND_DEVELOPED_ORBIT_EXPRESSIONS_M31

/-! Pointwise on the honest unit polar base there may be a different original box and primitive at each point; the actual global tensors still match. A complete rotating-branch physical target from one original
developed orbit, section, ADM normalization and forward transformed
fields. The native original metric, electric-magnetic tensor, and its
dual are pulled along the original stationary flow itself. There is
no chart C, inverse Kerr-Newman formula, mass or inferred end count
in the field inputs; C and all public labels are simultaneously outputs. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric Inverse KNParameters KNConverse ConverseGlue RestHarmonic ChartCovariance SpinClifford Tod4
open StationaryTransform StationaryRicci EMClassification.StationaryRotation
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_genuine_local_forward_polar_electrovac_on_the_same_original_section_is_enough_for_the_global_round_classification
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (M0:0<D.sameADMMass) (a β d γ:ℝ) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1)
    (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let Y:=fun q=>(Q q).val
    (∀x,∃w:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y∘w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y∘w.symm) (w x)).det) →
    ContMDiff CutModel STModel ∞ σ →
    let m:=D.sameADMMass
    let p:=knActualRoundParameters m a β d M0 a0 unit
    let P:=p.toPhysicalConverse
    let h:=knActualQToShiftedCartesian P
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d c A o Q σ
    let e:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos γ) (-Real.sin γ)
    let b:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.sin γ) (Real.cos γ)
    let L:=fun z:E=>((mfderiv STModel STModel raw (h z)):E→L[ℝ]E).comp (fderiv ℝ h z)
    let K:=fun z:E=>fun v:Inverse.V4=>L z (knActualNativeLatitudeVelocityFromUnitPolar m (knActualPositiveLatRadius (axisRead 2 z)) v)
    let g:=fun z:E=>knActualOriginalUnitRoundPhysicalMetricMatrix (K z) m (H.g (raw (h z)))
    let F:=fun z:E=>knActualOriginalUnitRoundPhysicalTwoMatrix (K z) m (e (raw (h z))) (b (raw (h z)))
    (∀z:knActualNativeQRoom (knExteriorOpenRadial P),
      let ψ:=knActualNativeQToUnitPolar m
      let κ:=knActualUnitPolarToNativeQ m
      let y:=ψ z.val
      ∃(V Φ:E→ℂ) (B:E→Two) (w:ℝ→E→Inverse.V4),
        KnActualForwardRoundSliceAt (g∘κ) V Φ (F∘κ) B w y (Real.sqrt ((axisRead 1 y-1)^2-d^2)) 
          (axisRead 1 y) a (axisRead 2 y) (axisRead 3 y) β) →
      MatchesElectricKNAt H p D.a⁻¹ γ ∧ ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro Y jets sig m p P h raw e b L K g F fromSource
  let R:=actualRecoveryRoundPolarHomeomorph c (actualRoundInnerRadius d) (actual_round_inner_radius_cases d d0).2.2
  let cylinder:=Q.trans R
  have polar (x): (cylinder x).2.val=Real.exp (-(cylinder x).1.val) • (Y x-c):=rfl
  obtain ⟨time,C,clock,gen,_⟩:=kn_actual_original_round_development_and_ADM_units_supply_the_entire_true_cartesian_chart_clock_and_Killing_generator H τ D p₀ p1 lip M0 a β d a0 d0 unit Y c A cylinder polar σ sect jets sig
  have native:=kn_actual_entire_inverse_cartesian_chart_and_derivative_equal_the_same_original_flow_section_reads H τ D M0 a β d a0 d0 unit c A o Q σ C clock
  apply kn_actual_dimensionally_and_dually_normalized_source_inverse_on_round_polar_legs_proves_the_entire_published_conclusion H D.orientation D.a⁻¹ γ time m a β d M0 a0 d0 unit C gen
  intro z
  dsimp only
  let r:=axisRead 1 z.val/m
  let θ:=Real.arccos (-(axisRead 2 z.val))
  let s:=knActualPositiveLatRadius (axisRead 2 z.val)
  let N:=Real.sqrt ((r-1)^2-d^2)
  obtain ⟨rp,dp,_,_⟩:=kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes m a β d γ M0 a0 d0 unit z 0 0
  have np:0<N:=Real.sqrt_pos.mpr dp
  have N2:N^2=(r-1)^2-d^2:=Real.sq_sqrt dp.le
  obtain ⟨sp,_,sinθ,_⟩:=kn_actual_positive_written_latitude_gives_the_original_round_polar_point_and_every_true_angular_vector (axisRead 2 z.val) (axisRead 3 z.val) z.property.2
  have pos:0<Real.sin θ:=sinθ.symm ▸ sp
  have hz:h z.val∈knActualShiftedFourCartesianOpen P:=by
    rw [show h z.val=_ from (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls P 0 0 z).1]
    exact (knActualCartesianWrite P (knActualNativeQProductMap (knExteriorOpenRadial P) z)).property
  obtain ⟨source,jac⟩:=native (h z.val) hz
  obtain ⟨V,Φ,B,w,primary⟩:=fromSource z
  let ψ:=knActualNativeQToUnitPolar m
  have S0:=kn_actual_the_genuine_normalized_polar_electrovac_supplies_the_point_values_at_each_native_dimensionful_latitude
    m M0 z.val z.property.2 g F V Φ B w N a β primary
  intro v q
  let j:=fun v:Inverse.V4=>fderiv ℝ h z.val (knActualNativeLatitudeVelocityFromUnitPolar m s v)
  let Z:=(β:ℂ)*(knU r a (Real.cos θ))^2*knWedges r a (Real.sin θ) v q
  change (m⁻¹)^2*H.g (C.invFun (h z.val)) (mfderiv STModel STModel C.invFun (h z.val) (j v)) (mfderiv STModel STModel C.invFun (h z.val) (j q))=_ ∧
    m⁻¹*e (C.invFun (h z.val)) (mfderiv STModel STModel C.invFun (h z.val) (j v)) (mfderiv STModel STModel C.invFun (h z.val) (j q))=Z.re ∧
    m⁻¹*b (C.invFun (h z.val)) (mfderiv STModel STModel C.invFun (h z.val) (j v)) (mfderiv STModel STModel C.invFun (h z.val) (j q))=Z.im
  rw [source,jac]
  obtain ⟨mg,mf,_⟩:=actual_round_original_ur_rank_metric_Maxwell g (V∘ψ) (Φ∘ψ) F (B∘ψ) (fun t=>w t∘ψ) z.val N r a θ (axisRead 3 z.val) β np rp pos S0.potential S0.charge S0.primitive S0.cylinder S0.firstDual S0.secondDual S0.firstReal S0.secondReal v q
  obtain ⟨rg,rf⟩:=kn_actual_same_real_physical_tensors_register_in_all_original_round_vectors m s (L z.val) (H.g (raw (h z.val))) (e (raw (h z.val))) (b (raw (h z.val))) v q
  rw [N2] at mg
  rw [S0.potential] at mf
  exact ⟨rg.symm.trans mg,congrArg Complex.re (rf.symm.trans mf),congrArg Complex.im (rf.symm.trans mf)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_genuine_local_forward_polar_electrovac_on_the_same_original_section_is_enough_for_the_global_round_classification
