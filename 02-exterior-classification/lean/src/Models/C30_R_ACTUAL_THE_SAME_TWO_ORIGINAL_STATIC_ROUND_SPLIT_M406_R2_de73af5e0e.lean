import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet
import TOD2_C30R_ACTUAL_ONE_ORIGINAL_DIVERGENCE_FIELD_THAT_IS_THE_INTRINSIC_GRADIENT_IN_EACH_OWN_CENTER_CHART_IS_THE_SAME_GRADIENT_AND_DENSITY_LAPLACIAN_IN_EVERY_REAL_NATIVE_CHART_M405_R3
import TOD2_FORWARD_KN_ACTUAL_TWO_REAL_C30R_SECTIONS_WITH_THEIR_OWN_TRUE_NORMAL_MAXIMALITY_AND_CONTACT_BOUND_CONSTRUCT_ONE_FULL_UNREFLECTED_PAIRED_DIRAC_GEOMETRY_AND_ACTUAL_KILLING_DERIVATIVES_M177
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_SPACELIKE_SECTION_AND_ITS_EXACT_INTRINSIC_GRAM_PAY_THE_FULL_WRITTEN_METRIC_POSITIVITY_SYMMETRY_AND_ALL_TRUE_SCALAR_JET_COORDINATE_REGISTRATION_RAW_M115
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_FIRST_GAUSS_GEOMETRY_AND_ITS_OWN_TRUE_DIFFERENTIALS_SELECT_THE_ORIGINAL_RADIAL_LOGARITHM_AND_THE_REAL_MAXWELL__H8B6F2D9BFD_M116
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117
import TOD2_FORWARD_KN_ACTUAL_REAL_GAUSS_LAPSE_AND_POTENTIAL_SMOOTH_AT_THEIR_OWN_CENTERS_IN_THE_ORIGINAL_PHYSICAL_ATLAS_ARE_SMOOTH_ON_EVERY_WHOLE_NAT_HC347E8E56C_M113
import integration_tod3.RecoveryActualConformalFlux

import TOD2_C30R_ACTUAL_THE_NON_MP_DEVELOPED_BRANCH_HAS_EXACTLY_ONE_ORIGINAL_INNER_LABEL_AND_A_GLOBAL_ROUND_SHELL_BEFORE_ANY_NUMERICAL_ADM_RADIUS_OR_ANGULAR_END_FRAME_HAS_BEEN_CALIBRATED_M230
import TOD2_C30R_ACTUAL_NON_MP_RAW_SECTIONS_ZERO_DIRAC_MARKS_AND_ONE_LOCAL_IMPROVED_SPIN_GERM_PER_ORBIT_FORCE_ONE_GENUINE_DEVELOPMENT_AND_THE_PARALLEL_ELECTRIC_HESSIAN_IN_EVERY_ORIGINAL_CHART_M265
import TOD2_C30R_ACTUAL_ALL_SIGNED_ERNST_HEIGHTS_AND_THE_COMPLETE_DIMENSIONFUL_KERR_NEWMAN_PARAMETER_BALANCE_ARE_FORCED_ON_THE_ONE_GLOBAL_ORIGINAL_MASS_SHELL_FROM_THE_TRUE_ROTATION_AND_MAXWELL_ROOMS_M344

/-! Keep the actual Maxwell differential of the original radial logarithm
on the very same physical atlas that generates the two classification
branches. Its density Laplacian is the divergence of the identical E-star
already in the Gauss book. In particular no static harmonic equation is
added as a new premise. -/
namespace EMClassification.Tod3.Recovery
open SpatialChartCovariance PairedGeometry SpinEnd EMClassification.PairedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem kn_atlas_scalar_in_native_charts_is_continuous
    {B:Type*} [TopologicalSpace B] (C:ActualSpatialMetricAtlas B) (f:B→ℝ)
    (s:restActualSpatialWrittenSmooth C f):Continuous f:=by
  rw [continuous_iff_continuousAt]
  intro q
  let e:=C.chart q
  have mem:q∈e.source:=C.memSource q
  have target:e q∈e.target:=e.map_source mem
  have comp:ContinuousAt ((f∘e.symm)∘e) q:=
    (((s q).continuousOn.continuousAt (e.open_target.mem_nhds target))).comp (e.continuousOn.continuousAt (e.open_source.mem_nhds mem))
  have lim:Tendsto ((f∘e.symm)∘e) (𝓝 q) (𝓝 (f q)):=by
    simpa only [Function.comp_apply,e.left_inv mem] using comp.tendsto
  exact lim.congr' ((e.open_source.eventually_mem mem).mono fun y hy=>congrArg f (e.left_inv hy))

theorem kn_actual_the_two_genuine_original_sections_and_the_same_zero_Dirac_book_pay_every_original_logarithmic_derivative_and_harmonic_equation_before_either_static_or_round_development_and_retains_its_same_actual_Gauss_first_jet
    {I:Type*} [Fintype I] (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mass:0<D.sameADMMass)
    (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (Inn:I→ℕ→Set (OrbitSpace H.flow H.outside)) (Out:ℕ→Set (OrbitSpace H.flow H.outside))
    (td:∀i,Antitone (Inn i)) (od:Antitone Out) (opened:∀i n,IsOpen (Inn i n))
    (lives:∀i n,(Inn i n).Nonempty) (dis:∀i j,i≠j→∀n,Disjoint (Inn i n) (Inn j n))
    (core:∀n,IsCompact ((⋃i,Inn i n)∪Out n)ᶜ)
    (high:∀k:ℝ,∃n,∀x∈Out n,k<knActualPhysicalOriginalRadialPotential H D x)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let κo:=fun q=>(σo q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po:=fun q=> -(V q).re
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let m:=knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀u:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q u)=0) →
    (∀q,0<N q ∧ N q≤m q) →
    (∀q,let p:=κ q
      let ch:=extChartAt STModel p
      let g:=coordTensor met p
      let e:=charts q
      let j:=ch∘(κ∘e.symm)
      let f:=fun v:SpaceModel=>chartForward p (κ (e.symm v)) (ν (e.symm v))
      actualGraphImmersionMaximalGauge g j f (e q)=0) →
    ContMDiff CutModel STModel ∞ σo → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<H.g (κo q) (mfderiv CutModel STModel κo q v) (mfderiv CutModel STModel κo q v)) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    ∃ (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (P:RestActualNativeSection C H.outside)
      (E₀ Z:RestActualSpatialDivergenceField C)
      (G:ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(po q+2))) (fun q=>actualNativeFullScalarCurvature (C.metric q) (C.chart q q)) E₀ Z)
      (K:OrbitSpace H.flow H.outside→M3) (G₁:ActualHorizontalPairedFirstGeometry G),
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C ∧ P.lift=κ ∧ (∀q,C.chart q=charts q ∨ C.chart q=knActualReflectedPhysicalOrbitChart (charts q)) ∧
      (∀q v,C.metric q v=knActualOriginalSectionIntrinsicMetric C κ met q v) ∧
      (∀q y i,E₀.vector q y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart q).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm B q y) i/actualHorizontalChartDensity (C.metric q) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b ∧
      (∀q,(G.S q).p=po q ∧ (G.S q).n=N q ∧ G.sigma q=1) ∧
      (∀q i j,K q i j=K q j i) ∧ (∀q,(∑i:Ix3,K q i i)=0) ∧
      (∀q,matrixSq (K q)=(G.S q).K₂) ∧ G₁.K=K ∧
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      restActualSpatialWrittenSmooth C N ∧
      ((∀q,defectQuadratic (G.S q)=0) → ∀inner:ℕ→OrbitSpace H.flow H.outside,
        Tendsto (N∘inner) atTop (𝓝 0) →
        let p:=knActualPhysicalOriginalRadialPotential H D
        let u:=fun q=>Real.log (p q+N q)
        (∀q,K q=0 ∧ E₀.divergence q=0) ∧
        ∃d:ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
          (∀q y,y∈(C.chart q).target→
            HasFDerivAt (u∘(C.chart q).symm)
              ((N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p∘(C.chart q).symm) y) y ∧
            actualRecoveryDensityLaplace (C.metric q) (u∘(C.chart q).symm) y=0) ∧
          ((1-β^2-d^2≠0 ∨ 0<d) →
          (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q)) →
          (∃L:ℝ,0≤L ∧ ∀q,N q≤1→sq3 (G.fE q)≤L) →
          (∀i (ε:ℝ),0<ε→∃n,∀x∈Inn i n,N x<ε) →
          (∃! _i:I,True) ∧ (∀q,dot3 (G.fE q) (G.X q)=0) ∧
            ∃ (Y:OrbitSpace H.flow H.outside→SpaceModel) (μ:ℝ) (c:SpaceModel),0<μ ∧
              (∀x,dist (Y x) c=μ*(p x+N x)) ∧
              (∀q z,z∈(C.chart q).target→actualRecoveryCovariantHessian (C.metric q) (u∘(C.chart q).symm) z=0) ∧
              (∃V:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (μ*d),∀x,(V x).val=Y x) ∧
              (∃L:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere,
                ∀x,(L x).1.val=u x-Real.log (actualRoundLapseScale d) ∧
                  (L x).2.val=Real.exp (-(L x).1.val) • ((μ*actualRoundLapseScale d)⁻¹ • (Y x-c))) ∧
              (∀q z,z∈(C.chart q).target→
                (∑j:Ix3,normCutSpatialPartial (u∘(C.chart q).symm) z j*actualRecoveryGradient (C.metric q) (u∘(C.chart q).symm) z j)=μ⁻¹^2) ∧
              ∃(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (v:V3) (speed ε:ℝ) (R₀:SpaceModel≃ₗᵢ[ℝ]SpaceModel),
                e.source=univ ∧ e.target=actualRecoveryRadialExterior c (μ*d) ∧ (∀x,e x=Y x) ∧
                ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
                0≤speed ∧ speed^2=sq3 v ∧ (actualSpatialTransferMatrix R₀.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
                (let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) met (fun z=>D.a⁻¹ • H.T z) (u∘e.symm)
                 (∀y∈e.target,(X y).ofLp=cross3 v (y-c).ofLp) ∧
                 ∀ρ angle φ:ℝ,μ*d<ρ→X (c+ρ • R₀ (WithLp.toLp 2 (actualRoundAngularPoint angle φ)))=
                    ρ • R₀ (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi angle φ))) ∧
                (ε=1 ∨ ε= -1) ∧ (∀q,(V q).im=ε*(μ*dot3 v ((dist (e q) c)⁻¹ • (e q-c).ofLp))) ∧
                μ^2*sq3 v=1-β^2-d^2 ∧ (μ*d)^2+(μ^2)^2*sq3 v+(μ*β)^2=μ^2 ∧
                ∀q y,y∈e.target∩(e.symm ⁻¹' (C.chart q).source)→
                  let f:=C.chart q∘e.symm
                  let j:=actualChartJacobian f y
                  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z)) q
                  j.transpose*C.metric q (f y)*j=(μ^2/dist y c^2) • (1:SpinRealMatrix) ∧
                  j.transpose *ᵥ actualRecoveryLogDifferentialAxis (u∘(C.chart q).symm) (f y)=(dist y c^2)⁻¹ • (y-c).ofLp ∧
                  actualRecoveryCovectorPull f ξ=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c v)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  let _:T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  let _:SimplyConnectedSpace (OrbitSpace H.flow H.outside):=rest_mass_actual_original_B_simply_connected H τ D
  intro κ κo met R Ω B b V po N m far Qe Qm charge β phase unit orth contact maxc so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,originalOrientation,pl,marks,cm,er,zr,vals,sy,tr,sq,physical,rows⟩:=
    kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet H D σo σ os hs n un la ν charts mem θ unit orth contact maxc so ss cc ci p₀ p₁
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have ec(q:OrbitSpace H.flow H.outside):ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target:=by
    rcases marks q with dir|ref
    · rw [dir];exact ⟨cc q,ci q⟩
    · rw [ref]
      have flip:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product H W (charts q) D.a⁻¹ (cc q) (ci q)
      exact ⟨flip.2.2.1,flip.2.2.2.1⟩
  have pc:restActualSpatialWrittenSmooth C po:=kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates C (fun q=>(ec q).1) (fun q=>(ec q).2) po (fun q=>(rows q).1)
  have nc:restActualSpatialWrittenSmooth C N:=kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates C (fun q=>(ec q).1) (fun q=>(ec q).2) N (fun q=>(rows q).2.1)
  have sameP : (fun q=>(G.S q).p)=po := funext (fun q=>(vals q).1)
  have sameN : (fun q=>(G.S q).n)=N := funext (fun q=>(vals q).2.1)
  let G₁ : ActualHorizontalPairedFirstGeometry G := {
    K := K
    Ksym := sy
    Ktrace := tr
    Ksq := sq
    pSmooth := by rw [sameP]; exact pc
    nSmooth := by rw [sameN]; exact nc
    potential := by rw [sameP]; exact fun q=>(rows q).2.2.1
    lapse := by rw [sameN]; exact fun q=>(rows q).2.2.2 }
  refine ⟨C,P,E₀,Z,G,K,G₁,originalOrientation,pl,marks,cm,er,zr,vals,sy,tr,sq,rfl,physical,nc,?_⟩
  intro zero inner trace p u
  obtain ⟨praw,conn,farP⟩:=kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ hs mass
  change po=p at praw
  have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart H D σ C ss (fun q=>(ec q).1) (fun q=>(ec q).2) p₁ cm).2
  obtain ⟨kv,d,non,rad,logJet,physicalLowered⟩:=kn_actual_the_physical_unreflected_Gauss_and_Killing_data_of_a_genuine_finite_face_choose_the_global_radial_logarithm_and_metric_Maxwell_gradient_without_a_cylinder_exhaustion_or_any_separate_unsigned_gap_equation conn G K sq po N (fun q=>⟨(vals q).1,(vals q).2.1⟩) (fun q=>(rows q).2.2.1) (fun q=>(rows q).2.2.2) (fun q=>(gram q _ ((C.chart q).map_source (C.memSource q))).1) (fun q=>(gram q _ ((C.chart q).map_source (C.memSource q))).2) (fun q=>actual_zero_defect_fields _ (zero q)) pc nc (fun q=>(contact q).1) inner trace (farP 0)
  rw [praw] at rad pc logJet physicalLowered
  have us:restActualSpatialWrittenSmooth C u:=fun q=>
    ((pc q).add (nc q)).log fun y _=>(add_pos (rad _).2 (contact _).1).ne'
  have sameCenter(q:OrbitSpace H.flow H.outside):
      (E₀.vector q (C.chart q q)).ofLp =
        actualRecoveryGradient (C.metric q) (u∘(C.chart q).symm) (C.chart q q) := by
    let y := C.chart q q
    let h := C.metric q y
    let w := (E₀.vector q y).ofLp
    let ξ : Tangent := fun i=>fderiv ℝ (u∘(C.chart q).symm) y (endUnitAxis i)
    have hy:y∈(C.chart q).target := (C.chart q).map_source (C.memSource q)
    have hξ:h.mulVec w=ξ := by
      funext i
      change (∑ j:Ix3,h i j*E₀.vector q y j) =
        fderiv ℝ (u∘(C.chart q).symm) y (endUnitAxis i)
      rw [(logJet q y hy).fderiv]
      exact (physicalLowered q y hy i).symm
    have hdet:IsUnit h.det := isUnit_iff_ne_zero.mpr (C.metricPositive q y hy).ne'
    change w=h⁻¹.mulVec ξ
    calc
      w=(h⁻¹*h).mulVec w := by rw [Matrix.nonsing_inv_mul h hdet,Matrix.one_mulVec]
      _=h⁻¹.mulVec (h.mulVec w) := by rw [Matrix.mulVec_mulVec]
      _=h⁻¹.mulVec ξ := congrArg (fun v:Tangent=>h⁻¹.mulVec v) hξ
  have lap:=kn_actual_zero_intrinsic_divergence_of_the_same_original_gradient_field_pays_the_written_density_harmonic_equation_on_every_true_native_chart
    C u us E₀ sameCenter (fun q=>(kv q).2)
  refine ⟨kv,d,non,rad,fun q y hy=>⟨logJet q y hy,lap q y hy⟩,?_⟩
  intro nonMP patch bounded low
  have dP(q):actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=N q • G.fE q:=by
    have dp:=(rows q).2.2.1
    change actualNativeFrameD (C.metric q) (po∘(C.chart q).symm) (C.chart q q)=_ at dp
    rw [praw,(vals q).2.1,(actual_zero_defect_fields _ (zero q)).2.2.2.2] at dp
    have c0:cross3 (G.X q) 0=0:=by ext i;fin_cases i <;> simp [cross3]
    rwa [c0,sub_zero] at dp
  obtain ⟨axial,Y,loc,whole⟩:=kn_actual_the_non_MP_alternative_of_the_same_two_original_sections_and_the_actual_zero_Dirac_book_produces_one_conformal_development_and_the_full_parallel_electric_Hessian_in_every_original_physical_room
    H D mass s sc sp σo σ os hs n un la ν C originalOrientation θ d G.S K G.fE G.X G.db G.b physical zero phase nonMP ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth (fun q=>(contact q).1) (fun q=>⟨add_pos (rad q).2 (contact q).1,(rad q).1⟩) cm (fun q z hz=>(gram q z hz).2) dP
    (fun q=>⟨(pc q).contDiffAt ((C.chart q).open_target.mem_nhds ((C.chart q).map_source (C.memSource q))),(rows q).2.1⟩) (fun q=>(rad q).2) bounded ⟨inner,trace⟩ patch
  have imp:∀r:ℝ,∃q,r<p q:=by simpa only [←praw] using farP
  obtain ⟨one,μ,c,mp,norm,r,ex,L,label⟩:=kn_actual_a_parallel_original_electric_potential_and_its_unbounded_far_value_determine_the_positive_intrinsic_radius_and_unique_genuine_inner_end_without_any_cartesian_or_angular_normalization_of_the_end
    C (inner 0) p N d non (fun q=>(rad q).2) (fun q=>(contact q).1) (fun q=>(rad q).1)
    (kn_atlas_scalar_in_native_charts_is_continuous C p pc) (kn_atlas_scalar_in_native_charts_is_continuous C N nc) imp Inn Out td od opened lives dis core low high Y loc us
    (fun q z hz=>(gram q z hz).1) (fun q z hz=>(gram q z hz).2)
    (fun q z hz=>⟨(whole q z hz).1,(whole q z hz).2.1⟩) (fun q z hz=>(whole q z hz).2.2)
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  let a:=fun q=>dot3 (G.fE q) (G.X q)
  have center(q:OrbitSpace H.flow H.outside):∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) v:=(gram q _ ((C.chart q).map_source (C.memSource q))).2
  have np(q):0<N q:=(contact q).1
  have gap(q):0<p q+N q ∧ p q^2-N q^2=d^2:=⟨add_pos (rad q).2 (np q),(rad q).1⟩
  have jet(q:OrbitSpace H.flow H.outside):
      let e:=C.chart q
      HasFDerivAt (u∘e.symm) ((N q)⁻¹ • fderiv ℝ (p∘e.symm) (e q)) (e q):=by
    intro e
    have h:e.symm (e q)=q:=e.left_inv (C.memSource q)
    have pz:=((pc q).contDiffAt (e.open_target.mem_nhds (e.map_source (C.memSource q)))).differentiableAt (by simp)
    have nz:=((nc q).contDiffAt (e.open_target.mem_nhds (e.map_source (C.memSource q)))).differentiableAt (by simp)
    have hz:e q∈e.target:=e.map_source (C.memSource q)
    have uz:DifferentiableAt ℝ (u∘e.symm) (e q):=((us q).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
    have vals:=(kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity (p∘e.symm) (N∘e.symm) (e q) d pz nz (np (e.symm (e q))) ((gap (e.symm (e q))).1) (Filter.Eventually.of_forall (fun z=>(gap (e.symm z)).2)))
    have exactRow:fderiv ℝ (u∘e.symm) (e q)=(N q)⁻¹ • fderiv ℝ (p∘e.symm) (e q):=by
      ext v
      have row:fderiv ℝ (p∘e.symm) (e q) v=N q*fderiv ℝ (u∘e.symm) (e q) v:=by
        have vv:=vals v
        change fderiv ℝ (p∘e.symm) (e q) v=N (e.symm (e q))*fderiv ℝ (u∘e.symm) (e q) v at vv
        rwa [h] at vv
      change fderiv ℝ (u∘e.symm) (e q) v=(N q)⁻¹*(fderiv ℝ (p∘e.symm) (e q) v)
      rw [row,←mul_assoc,inv_mul_cancel₀ (np q).ne',one_mul]
    exact exactRow ▸ uz.hasFDerivAt
  have frame:∀q,EqOn (a∘(C.chart q).symm) (actualRecoveryAxialElectricRead (u∘(C.chart q).symm) (actualNativeRaiseCovector (C.metric q) (ξ q))) (C.chart q).target:=
    (kn_actual_the_Cartan_quantity_measured_in_the_one_chosen_true_Dirac_frame_at_each_original_orbit_is_literally_the_intrinsic_axial_scalar_of_the_same_section_and_is_its_actual_native_shift_contraction_on_the_entire_target_of_every_other_chart H D σ hs ν C θ G.S K G.fE G.X G.db G.b physical ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth np center dP jet us).2
  have tang(q z)(hz:z∈(C.chart q).target):actualRecoveryAxialElectricRead (u∘(C.chart q).symm) (actualNativeRaiseCovector (C.metric q) (ξ q)) z=0:=
    (frame q hz).symm.trans (axial _)
  have fixed:=kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen H D σo σ os hs n un la C originalOrientation θ G.S K G.fE G.X G.db G.b physical zero ss (fun q=>(ec q).1) (fun q=>(ec q).2) cm center
  have kp:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp ss
  have price(q z)(hz:z∈(C.chart q).target):(C.metric q z).transpose=C.metric q z ∧ ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q z) w:=
    ⟨Matrix.ext fun i j=>(gram q z hz).1 j i,(gram q z hz).2⟩
  obtain ⟨F,Fread⟩:=ex
  obtain ⟨e,full,scope,eY,ef,ei,v,speed,R₀,vel,vs,det,rot,germs⟩:=
    kn_actual_the_complete_developed_original_exterior_and_its_intrinsic_stationary_shift_determine_the_smooth_global_metric_rotation_and_all_three_unscaled_polar_germs_without_a_shell_chart_or_a_Killing_field_as_input C (inner 0) Y c μ (μ*d) mp (mul_nonneg mp.le non) u κ met (fun z=>D.a⁻¹ • H.T z)
      (fun q=>kp.contMDiffAt.mdifferentiableAt (by simp)) (fun q=>(ec q).1) (fun q=>(ec q).2)
      (fun q=>by change dist (Y q) c=μ*Real.exp (Real.log (p q+N q)); rw [Real.exp_log (gap q).1];exact r q)
      F Fread us price (fun q z hz=>⟨(whole q z hz).1,(whole q z hz).2.1⟩) fixed tang
  have mag:=kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected H D mass s sc sp σo σ os hs n un la ν C originalOrientation θ d G.S K G.fE G.X G.db G.b physical zero phase ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth np gap cm (fun q z hz=>(gram q z hz).2)
  obtain ⟨ε,he,magnetic,balance,par⟩:=kn_actual_one_global_true_stationary_rotation_and_its_actual_Maxwell_and_Komar_cells_determine_the_continuous_original_signed_magnetic_height_at_every_single_orbit_and_its_dimensional_Kerr_parameters C (inner 0) e c v (μ*d) μ β d (mul_nonneg mp.le non) mp full scope ei (fun q=>(ec q).1) (fun q=>(V q).im) u ξ
    (fun q=>price q _ ((C.chart q).map_source (C.memSource q))) (fun q i=>((fixed q _ ((C.chart q).map_source (C.memSource q))).1 i).differentiableAt (by simp)) germs mag
  exact ⟨one,axial,Y,μ,c,mp,r,fun q z hz=>(whole q z hz).2.2,⟨F,Fread⟩,⟨L,label⟩,norm,e,v,speed,ε,R₀,full,scope,eY,ef,ei,vel,vs,det,rot,he,magnetic,balance,par,germs⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_genuine_original_sections_and_the_same_zero_Dirac_book_pay_every_original_logarithmic_derivative_and_harmonic_equation_before_either_static_or_round_development_and_retains_its_same_actual_Gauss_first_jet
