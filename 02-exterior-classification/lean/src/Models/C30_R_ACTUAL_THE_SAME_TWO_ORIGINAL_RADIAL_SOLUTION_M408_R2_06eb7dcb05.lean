import TOD2_C30R_ACTUAL_THE_SAME_COMPLETE_ORIGINAL_HARMONIC_RADIAL_BOOK_AND_THE_ONE_HODGE_POSITIVE_ROUND_FRAME_REGISTER_PHYSICAL_KERR_ROTATION_ON_ALL_AXES_M407_R2
import TOD2_C30R_ACTUAL_THE_ZERO_RADIAL_CONSTANT_AND_EXTREME_ORIGINAL_CHARGE_OF_THE_SAME_HARMONIC_DIRAC_BOOK_FORCE_THE_REAL_STATIC_CLASSIFICATION_WITHOUT_NEW_SPINORS_M409_R2
import TOD2_C30R_ACTUAL_THE_INTRINSIC_NON_MP_CONE_LENGTH_EQUALS_THE_MEASURED_OLD_ADM_MASS_FROM_ONLY_THE_VALUE_MONOPOLE_THE_TRUE_COVARIANT_GRAM_AND_THE_EXACT_ORIGINAL_EIKONAL_LAW_M380_R2
import TOD2_C30R_ACTUAL_ONE_HODGE_ORIENTED_LOGARITHMIC_NON_MP_DEVELOPMENT_AT_THE_TRUE_ADM_MASS_AND_THE_REAL_ROTATION_GIVE_THE_ENTIRE_PUBLISHED_KERR_NEWMAN_EXTERIOR_WITH_BOTH_PHYSICAL_CHARGES_AND_ALL_AXES_M377_R3

/-! One Gauss/Dirac book on the two genuine geometric sections is used
in both branches. The same Maxwell divergence pays the radial harmonic
equation before the split. The complement of the round-shell inequality
uses the same local improved spinors (only a constant logarithmic shift)
and the original marked cylindrical geometry, not a separate static
solution, model chart or harmonic equation. -/
namespace EMClassification.Tod3.Recovery
open SpatialChartCovariance PairedGeometry SpinEnd EMClassification.PairedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def KnActualOriginalTwoBranchesFromTheSameRawSectionsAndDiracWithActualGaussFirstJet
    {I:Type*} [Fintype I] (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mass:0<D.sameADMMass)
    (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (pADM:NNReal) (pAD: pADM<1) (lip:LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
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
    (mem:∀q,q∈(charts q).source) (θ:ℝ) : Prop :=
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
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
          (((1-β^2-d^2≠0 ∨ 0<d) →
          (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q)) →
          (∃L:ℝ,0≤L ∧ ∀q,N q≤1→sq3 (G.fE q)≤L) →
          (∀i (ε:ℝ),0<ε→∃n,∀x∈Inn i n,N x<ε) →
          (∃! _i:I,True) ∧
            ∃k:KNParameters,k.mass=D.sameADMMass ∧ k.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
              (k.degenerate↔d=0) ∧ k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
              MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
            (¬(1-β^2-d^2≠0 ∨ 0<d) →
              (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q)) →
              ∀(o:OrbitSpace H.flow H.outside)(Rout:ℝ){k:ℕ}{Ang:Type*}[TopologicalSpace Ang][CompactSpace Ang][Nonempty Ang],
              ∀(ends:ActualRecoveryOriginalCylinderEnds C (fun q=>Real.exp (Real.log ((G.S q).n))) (C.chart o).symm Rout k Ang)
                (e₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (r₀:ℝ),
                e₀.target={z|r₀<‖z‖} → charts o=e₀ →
                (∀y∈e₀.target,(D.product (0,e₀.symm y)).val=
                  restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) →
                Complex.normSq charge=1 ∧
                ∃(P:MPCenters k)(Fwd:ChartDiffeo H.outside (MPregion P))(angle:ℝ)
                  (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
                  (angle=θ ∨ angle= -θ) ∧ MatchesMPInAt H P D.a⁻¹ angle Fwd ∧
                  e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
                  (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=((G.S q).n)⁻¹) ∧
                  (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀v≥B,∀z,e (ends.cylinder i (v,z))∈V) ∧
                  (∀q t,Fwd.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
                  ExteriorClassificationConclusion H)))

theorem kn_actual_the_same_original_two_sections_and_the_single_zero_cost_Dirac_book_force_the_full_original_einstein_maxwell_exterior_into_its_Kerr_Newman_or_static_branch_with_the_same_radial_solution_and_no_model_chart_input_and_retains_its_same_actual_Gauss_first_jet
    {I:Type*} [Fintype I] (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mass:0<D.sameADMMass)
    (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (pADM:NNReal) (pAD: pADM<1) (lip:LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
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
    (mem:∀q,q∈(charts q).source) (θ:ℝ) :
    KnActualOriginalTwoBranchesFromTheSameRawSectionsAndDiracWithActualGaussFirstJet H D mass s sc sp pADM pAD lip Inn Out td od opened lives dis core high σo σ os hs n un la ν charts mem θ := by
  unfold KnActualOriginalTwoBranchesFromTheSameRawSectionsAndDiracWithActualGaussFirstJet
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro κ κo met R Ω B b V po N m far Qe Qm charge β phase unit orth contact maxc so ss cc ci ps₀ ps₁
  obtain ⟨C,P,E₀,Z,G,K,G₁,orient,pl,marks,cm,er,zr,vals,sy,traceK,sq,sameK,physical,lapseSmooth,tail⟩:=
    kn_actual_the_same_original_harmonic_Dirac_book_and_two_real_sections_also_produce_the_Hodge_marked_entire_round_development_with_exact_signed_angular_height_and_true_rotating_shift_and_retains_its_same_actual_Gauss_first_jet H D mass s sc sp Inn Out td od opened lives dis core high σo σ os hs n un la ν charts mem θ phase unit orth contact maxc so ss cc ci ps₀ ps₁
  refine ⟨C,P,E₀,Z,G,K,G₁,orient,pl,marks,cm,er,zr,vals,sy,traceK,sq,sameK,physical,lapseSmooth,?_⟩
  intro zero inner trN p u
  obtain ⟨kv,d,dn,rad,logBook,branch⟩:=tail zero inner trN
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have ec(q:OrbitSpace H.flow H.outside):ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target:=by
    rcases marks q with dir|ref
    · rw [dir];exact ⟨cc q,ci q⟩
    · rw [ref]
      have flip:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product H W (charts q) D.a⁻¹ (cc q) (ci q)
      exact ⟨flip.2.2.1,flip.2.2.2.1⟩
  have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart H D σ C ss (fun q=>(ec q).1) (fun q=>(ec q).2) ps₁ cm).2
  refine ⟨kv,d,dn,rad,logBook,?_,?_⟩
  · intro nonMP spin bound low
    obtain ⟨one,_orth,Y,μ,c,μpos,radius,_hes,_homeo,logEx,energy,e,v,speed,ε,axis,full,_scope,eY,ef,ei,vel,vs,det,sgn,rot,hand,_height,balance,_par,germs⟩:=
      branch nonMP spin bound low
    have np(q):0<N q:=(contact q).1
    have gap(q):0<p q+N q ∧ (p q)^2-(N q)^2=d^2:=⟨add_pos (rad q).2 (np q),(rad q).1⟩
    have whole(q):‖e q-c‖=μ*(p q+N q):=by rw [←dist_eq_norm,eY];exact radius q
    have signal(q):‖e q-c‖/μ=p q+N q:=(div_eq_iff μpos.ne').mpr ((whole q).trans (mul_comm _ _))
    have us:restActualSpatialWrittenSmooth C u:=by
      intro q y hy
      let a:=C.chart q
      let k:=a.symm y
      have ek:k∈e.source:=full.symm ▸ mem_univ k
      have geom:ContDiffAt ℝ ∞ (e∘a.symm) y:=contMDiffAt_iff_contDiffAt.mp ((ef.contMDiffAt (e.open_source.mem_nhds ek)).comp y ((ec q).2.contMDiffAt (a.open_target.mem_nhds hy)))
      have dpos:0<‖e k-c‖:=by rw [whole];exact mul_pos μpos (gap k).1
      have nz:e k-c≠0:=norm_pos_iff.mp dpos
      have ns:ContDiffAt ℝ ∞ (fun x:SpaceModel=>‖e (a.symm x)-c‖) y:=(contDiffAt_norm ℝ nz).comp y (geom.sub contDiffAt_const)
      have same:(u∘a.symm)=(fun z:SpaceModel=>Real.log (‖e (a.symm z)-c‖/μ)):=by
        funext z
        change Real.log (p (a.symm z)+N (a.symm z))=_
        rw [signal]
      rw [show C.chart q=a from rfl,same]
      exact ((ns.div_const μ).log (div_pos dpos μpos).ne').contDiffWithinAt
    have measured:=kn_actual_the_intrinsic_non_MP_shell_length_is_the_measured_original_ADM_mass_from_the_actual_value_monopole_alone_and_the_genuine_same_point_horizontal_eikonal_energy H D mass s sc sp σo σ os hs n un la ν C orient θ d G.S K G.fE G.X G.db G.b physical dn μ μpos zero phase ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth np gap cm (fun q y hy=>(gram q y hy).2) (fun q=>(gram q _ ((C.chart q).map_source (C.memSource q))).1) us energy
    subst μ
    have cells:=kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected H D mass s sc sp σo σ os hs n un la ν C orient θ d G.S K G.fE G.X G.db G.b physical zero phase ss (fun q=>(ec q).1) (fun q=>(ec q).2) unit orth np gap cm (fun q y hy=>(gram q y hy).2)
    let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
    have capped(q:OrbitSpace H.flow H.outside):sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))≤1:=by
      obtain ⟨O,_,here,_,_,cell⟩:=cells q
      have h:=(cell _ here).2
      change ((V ((C.chart q).symm (C.chart q q))).im)^2+sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))=1-β^2-d^2 at h
      linarith only [h,sq_nonneg ((V ((C.chart q).symm (C.chart q q))).im),sq_nonneg β,sq_nonneg d]
    have vanish(q):(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0:=by
      obtain ⟨_,ea,bb,_,mb⟩:=actual_zero_defect_fields _ (zero q)
      exact ⟨ea,bb,mb⟩
    obtain ⟨L,logL⟩:=logEx
    have cart(q):(L q).1.val=u q-Real.log (actualRoundLapseScale d) ∧
        (L q).2.val=Real.exp (-(L q).1.val) • ((D.sameADMMass*actualRoundLapseScale d)⁻¹ • (e q-c)):=by rw [eY];exact logL q
    have hGram(y:SpaceModel)(hy:y∈e.target):
        let q:=e.symm y
        let j:=actualChartJacobian (C.chart q∘e.symm) y
        j.transpose*C.metric q (C.chart q q)*j=(D.sameADMMass^2/dist y c^2) • (1:SpinRealMatrix):=by
      intro q j
      exact (germs q y ⟨hy,C.memSource q⟩).1
    have budget:D.sameADMMass^2*speed^2=1-β^2-d^2:=by rw [vs];exact balance
    obtain ⟨k,km,_ang,kr,extremal,el,ma,ident,concl⟩:=kn_actual_a_single_logarithmic_development_at_the_measured_original_mass_and_the_real_signed_Killing_axis_force_the_public_global_Kerr_Newman_classification_without_specifying_any_four_dimensional_chart_any_Kerr_fields_or_any_charge_phase_at_the_axes H D σo σ os hs n un la C orient θ G.S K G.fE G.X G.db G.b physical vanish mass s sc sp pADM pAD lip speed d ε vel dn hand c axis det (inner 0) L e full N
      (fun q=>⟨(rad q).2,np q,(rad q).1⟩) cart ss ef ei (fun q=>(ec q).1) (fun q=>(ec q).2) sgn phase budget cm
      (fun q=>⟨(gram q _ ((C.chart q).map_source (C.memSource q))).1,(gram q _ ((C.chart q).map_source (C.memSource q))).2,capped q⟩)
      hGram (fun ρ a φ gt=>⟨(rot.2 ρ a φ gt).2.1,(rot.2 ρ a φ gt).2.2.1,(rot.2 ρ a φ gt).2.2.2.2⟩)
    exact ⟨one,k,km,kr,extremal,el,ma,ident,concl⟩
  · intro complement spin o Rout k Ang _ _ _ ends e₀ r₀ rawTar rawName cut
    obtain ⟨rawPotential,_,_⟩:=
      kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ hs mass
    have sameP : po=p := rawPotential
    let N₁ := fun q=>(G.S q).n
    have sameN : N₁=N := funext fun q=>(vals q).2.1
    let u₁ := fun q=>Real.log (po q+N₁ q)
    have sameU : u₁=u := by
      funext q
      exact congrArg Real.log (congrArg₂ (·+·) (congrFun sameP q) (congrFun sameN q))
    have ns₁ : restActualSpatialWrittenSmooth C N₁ := by rw [sameN]; exact lapseSmooth
    have rad₁ : ∀q, (po q)^2-(N₁ q)^2=d^2 ∧ 0<po q := by
      rw [sameP,sameN]
      exact rad
    have log₁ : ∀q y,y∈(C.chart q).target→
        HasFDerivAt (u₁∘(C.chart q).symm)
          ((N₁ ((C.chart q).symm y))⁻¹ • fderiv ℝ (po∘(C.chart q).symm) y) y ∧
        actualRecoveryDensityLaplace (C.metric q) (u₁∘(C.chart q).symm) y=0 := by
      rw [sameU,sameP,sameN]
      exact logBook
    have spin₁ : ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u₁ q) := by rw [sameU];exact spin
    have trans(a b x:OrbitSpace H.flow H.outside)(hx:x∈(C.chart a).source∩(C.chart b).source):
        ContDiffAt ℝ ∞ (C.transition a b) (C.chart a x) := by
      let ea:=C.chart a
      let eb:=C.chart b
      have ht : ea x∈ea.target := ea.map_source hx.1
      have inv : ContMDiffAt NativeSpaceModel CutModel ∞ ea.symm (ea x) :=
        (ec a).2.contMDiffAt (ea.open_target.mem_nhds ht)
      have fw : ContMDiffAt CutModel NativeSpaceModel ∞ eb x :=
        (ec b).1.contMDiffAt (eb.open_source.mem_nhds hx.2)
      have atx : ea.symm (ea x)=x := ea.left_inv hx.1
      rw [←atx] at fw
      change ContDiffAt ℝ ∞ (eb∘ea.symm) (ea x)
      exact contMDiffAt_iff_contDiffAt.mp (fw.comp (ea x) inv)
    have parity : C.chart o=e₀ ∨ C.chart o=knActualReflectedPhysicalOrbitChart e₀ := by
      simpa only [rawName] using marks o
    have nativeRaw : ContMDiffOn NativeSpaceModel CutModel ∞ e₀.symm e₀.target := by
      rw [←rawName]
      exact ci o
    obtain ⟨ex,_sameDerivative,centers,Fwd,angle,e,ph,matched,whole,rangeE,reciprocal,lim,clock,conclude⟩:=
      kn_actual_the_complement_of_the_original_non_MP_parameter_alternative_classifies_the_same_genuine_exterior_from_its_existing_unshifted_harmonic_Dirac_book_and_no_second_spinor H D mass s sc sp σo σ os hs n un la C orient θ G K physical
        (fun q=>(vals q).1) zero d dn rad₁ complement phase ss (fun q=>(ec q).1) (fun q=>(ec q).2)
        cm ns₁ log₁ pADM pAD lip o Rout trans (fun q y hy=>(gram q y hy).1)
        (fun q y hy=>(gram q y hy).2) spin₁ ends e₀ r₀ rawTar parity cut nativeRaw
    exact ⟨ex,centers,Fwd,angle,e,ph,matched,whole,rangeE,reciprocal,lim,clock,conclude⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_two_sections_and_the_single_zero_cost_Dirac_book_force_the_full_original_einstein_maxwell_exterior_into_its_Kerr_Newman_or_static_branch_with_the_same_radial_solution_and_no_model_chart_input_and_retains_its_same_actual_Gauss_first_jet
