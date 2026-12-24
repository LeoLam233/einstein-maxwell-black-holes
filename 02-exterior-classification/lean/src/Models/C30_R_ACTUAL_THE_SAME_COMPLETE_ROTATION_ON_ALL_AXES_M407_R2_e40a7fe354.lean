import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_FIELDS_PRODUCE_THE_COMPLETE_WRITTEN_LOGARITHMIC_GRADIENT_AND_HARMONIC_POTENTIAL_BEFORE_THE_STATIC_ROUND_SPLIT_M406_R2
import TOD2_C30R_ACTUAL_ONE_PHYSICAL_HODGE_ORIENTATION_FROM_THE_REAL_STATIONARY_COLUMN_DETERMINES_THE_GLOBAL_SIGN_OF_THE_TRUE_ROTATING_ERNST_POTENTIAL_THROUGHOUT_THE_SHELL_EVEN_WHEN_THE_SPIN_IS_ZERO_M332
import TOD2_C30R_ACTUAL_THE_ONE_PHYSICAL_SIGN_OF_THE_ERGOREGION_ERNST_HEIGHT_AND_THE_TRUE_SPATIAL_ROTATION_SIMULTANEOUSLY_REGISTER_THE_SIGNED_LATITUDE_AND_AZIMUTHAL_KERR_SHIFT_IN_EVERY_DIRECTION_M342

/-! The true spacetime Hodge orientation now singles out one polar frame on the full physical one-end development, including in the uncharged or non-spinning cases. The polar height and the dimensionful true Killing shift are read at precisely the same orbit. -/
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

theorem kn_actual_the_same_original_harmonic_Dirac_book_and_two_real_sections_also_produce_the_Hodge_marked_entire_round_development_with_exact_signed_angular_height_and_true_rotating_shift_and_retains_its_same_actual_Gauss_first_jet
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
                0≤speed ∧ speed^2=sq3 v ∧ (actualSpatialTransferMatrix R₀.toContinuousLinearEquiv.toContinuousLinearMap).det=ε ∧
                (∀y∈e.target,restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm) y=ε) ∧
                (let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) met (fun z=>D.a⁻¹ • H.T z) (u∘e.symm)
                 (∀y∈e.target,(X y).ofLp=cross3 v (y-c).ofLp) ∧
                 ∀ρ a φ:ℝ,μ*d<ρ→let y:=c+ρ • R₀ (WithLp.toLp 2 (actualRoundAngularPoint a φ))
                                y∈e.target ∧ dist y c=ρ ∧ (V (e.symm y)).im= -(μ*speed)*Real.cos a ∧
                                X y=ρ • R₀ (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi a φ)) ∧
                                μ • X y=ρ • R₀ (WithLp.toLp 2 ((-(μ*speed)) • actualRoundAngularPhi a φ))) ∧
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
  intro κ κo met R Ω B b V po N m far Qe Qm charge β phase unit orth contact maxc so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,G₁,originalOrientation,pl,marks,cm,er,zr,vals,sy,tr,sq,sameK,physical,ns,rest⟩:=
    kn_actual_the_two_genuine_original_sections_and_the_same_zero_Dirac_book_pay_every_original_logarithmic_derivative_and_harmonic_equation_before_either_static_or_round_development_and_retains_its_same_actual_Gauss_first_jet H D mass s sc sp Inn Out td od opened lives dis core high σo σ os hs n un la ν charts mem θ phase unit orth contact maxc so ss cc ci p₀ p₁
  refine ⟨C,P,E₀,Z,G,K,G₁,originalOrientation,pl,marks,cm,er,zr,vals,sy,tr,sq,sameK,physical,ns,?_⟩
  intro zero inner trace p u
  obtain ⟨kv,d,non,rad,gradientAndLaplace,branch⟩:=rest zero inner trace
  refine ⟨kv,d,non,rad,gradientAndLaplace,?_⟩
  intro nonMP spin bound low
  obtain ⟨one,axial,Y,μ,c,mp,r,hes,ex,logEx,energy,e,v,speed,_ε,_R,full,scope,eY,ef,ei,vel,vs,_,rot,_,_,_,_,germs⟩:=branch nonMP spin bound low
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have ec(q:OrbitSpace H.flow H.outside):ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target:=by
    rcases marks q with dir|ref
    · rw [dir];exact ⟨cc q,ci q⟩
    · rw [ref]
      have flip:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product H W (charts q) D.a⁻¹ (cc q) (ci q)
      exact ⟨flip.2.2.1,flip.2.2.2.1⟩
  have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart H D σ C ss (fun q=>(ec q).1) (fun q=>(ec q).2) p₁ cm).2
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  have center(q:OrbitSpace H.flow H.outside):∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) w:=(gram q _ ((C.chart q).map_source (C.memSource q))).2
  have np(q):0<N q:=(contact q).1
  have gap(q):0<p q+N q ∧ p q^2-N q^2=d^2:=⟨add_pos (rad q).2 (np q),(rad q).1⟩
  have fixed:=kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen H D σo σ os hs n un la C originalOrientation θ G.S K G.fE G.X G.db G.b physical zero ss (fun q=>(ec q).1) (fun q=>(ec q).2) cm center
  have kp:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp ss
  have price(q z)(hz:z∈(C.chart q).target):(C.metric q z).transpose=C.metric q z ∧ ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q z) w:=
    ⟨Matrix.ext fun i j=>(gram q z hz).1 j i,(gram q z hz).2⟩
  have mag:=kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected H D mass s sc sp σo σ os hs n un la ν C originalOrientation θ d G.S K G.fE G.X G.db G.b physical zero phase ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth np gap cm (fun q z hz=>(gram q z hz).2)
  have mark(q:OrbitSpace H.flow H.outside):restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart q).symm) (C.chart q q)=1:=by
    obtain ⟨_,_,_,_,_,_,_,sign,_⟩:=kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections H D σo σ os hs n un la C q θ ss (ec q).1 (ec q).2 (originalOrientation q) (cm q)
    exact sign.self_of_nhds
  obtain ⟨ε,hand,sgn,height,balance,par⟩:=kn_actual_on_one_connected_physical_round_development_the_true_induced_spacetime_Hodge_sign_is_exactly_the_pseudoscalar_sign_in_the_signed_rotating_Ernst_potential_even_when_the_rotation_vanishes
    H D.orientation κ kp (fun q=>(σ q).property) C (inner 0) e c v (μ*d) μ β d (mul_nonneg mp.le non) mp full scope ei (fun q=>(ec q).1) (fun q=>(ec q).2) mark (fun q=>(V q).im) u ξ
    (fun q=>price q _ ((C.chart q).map_source (C.memSource q))) (fun q i=>((fixed q _ ((C.chart q).map_source (C.memSource q))).1 i).differentiableAt (by simp)) germs mag
  let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) met (fun z=>D.a⁻¹ • H.T z) (u∘e.symm)
  obtain ⟨R₀,det,polar⟩:=kn_actual_the_global_signed_original_Ernst_height_itself_and_the_true_angular_shift_select_a_single_polar_frame_even_on_the_equator_and_axes_and_return_exactly_the_same_nonnegative_dimensionful_spin_component e c v X (fun q=>(V q).im) μ d speed ε mp non vel vs hand scope rot.1 height
  exact ⟨one,axial,Y,μ,c,mp,r,hes,ex,logEx,energy,e,v,speed,ε,R₀,full,scope,eY,ef,ei,vel,vs,det,sgn,⟨rot.1,polar⟩,hand,height,balance,par,germs⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_harmonic_Dirac_book_and_two_real_sections_also_produce_the_Hodge_marked_entire_round_development_with_exact_signed_angular_height_and_true_rotating_shift_and_retains_its_same_actual_Gauss_first_jet
