import TOD2_C30R_ACTUAL_IN_THE_EXTREME_ZERO_RADIAL_BRANCH_THE_SAME_UNREFLECTED_DIRAC_EQUALITY_FORCES_ZERO_SHIFT_THE_COMPLETE_ORIGINAL_CONFORMASTATIC_METRIC_AND_ITS_SIGNED_DYONIC_FARADAY_ON_ALL_DOC_TANGENTS_M382_R3
import TOD2_C30R_ACTUAL_THE_HORIZONTAL_LEGS_OF_EVERY_GENUINE_ORIGINAL_DOC_TANGENT_MEASURE_EXACTLY_THE_SECTION_GRAM_IN_THE_DIFFERENTIAL_OF_ITS_OWN_ORBIT_CHART_WITHOUT_ANY_MODEL_IDENTIFICATION_M128_R2
import TOD2_C30R_ACTUAL_A_SINGLE_OPTICAL_DEVELOPMENT_IN_THE_ACTUAL_HODGE_POSITIVE_DIRAC_ATLAS_AND_THE_UNREFLECTED_ADM_GAUGE_CLASSIFIES_EVERY_GENUINE_STATIC_END_WITHOUT_IDENTIFYING_THE_TWO_ORIENTATIONS_M156
import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates
import integration_tod3.RecoveryActualOriginalOrbitalLapseAndNativeSpaceHaveNoStationaryJetBeforeModels
import integration_tod3.RecoveryActualAllOriginalPositiveStaticCasesFromOneGenuineMarkedEndAndOneNativeForwardSection

/-! Static branch: no earlier four-dimensional match is presumed; the actual clock and rank supply the premodel, the one true developed potential then supplies every center, the signed fields and the published classification. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


set_option maxHeartbeats 15000000
/- No developed Euclidean coordinate or MP center is used.  The original
radial electric seed is fixed by the same Dirac lapse and section clock;
its dual is taken in the genuine, marked, initially untransformed spacetime.
In particular the "old" two-tensor slot of the development is an output. -/
set_option maxHeartbeats 12000000 in
theorem kn_actual_the_same_double_zero_Dirac_branch_produces_the_whole_physical_premodel_rank_one_metric_Maxwell_and_rotation_book_in_its_own_registered_orbit_atlas_without_an_independent_old_tensor_or_electric_seed
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let p₄:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let f:=fun z:M=>(1+(p₄ z)⁻¹)⁻¹
    let seed:MetricField M:=fun x=>
      let df:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel f x
      df.smulRight (dt x)-(dt x).smulRight df
    let dual:=actualOrientedDual D.orientation H.g seed
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    let u:=fun q=>Real.log (N q)
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq Q=1 →
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C (fun q=>(σ q).val)
      (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    ActualDualOn H.outside H.g seed dual ∧
      (∀x∈H.outside,∀v w:TVec x,H.F x v w=Real.cos θ*seed x v w+Real.sin θ*dual x v w) ∧
      (∀z:H.actualOutsideOpen,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u seed z):=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt p₄ f seed dual c t R E₀ Z G K N u src preg zero rad extremal phase ss ce ci sameMetric
  let N₄:=actualRecoveryOriginalOrbitLapse H u
  let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
  let T:=fun x:M=>D.a⁻¹ • H.T x
  have met:=kn_actual_the_double_zero_branch_of_one_genuine_original_Dirac_Gauss_equality_has_the_full_conformastatic_original_metric_with_the_literal_Majumdar_Papapetrou_harmonic_scale_on_all_DOC_tangents H D mass r rc rp σo σ os sec n un la C θ G K src preg zero rad extremal ss ce ci
  have mag:=kn_actual_the_double_zero_original_Dirac_branch_gives_the_full_original_Faraday_and_its_marked_Hodge_as_one_dyonic_rotation_of_the_actual_differential_of_the_inverse_MP_scale_wedged_with_the_same_DOC_clock H D mass r rc rp σo σ os sec n un la C orient θ G K src preg zero rad extremal phase ss ce ci
  have space:=kn_actual_the_spacetime_metric_of_the_clock_horizontal_projection_of_two_arbitrary_DOC_tangents_is_already_the_physical_orbit_chart_Gram_on_its_own_original_projection_derivative H D σ sec C ss ce ci sameMetric
  have nq(z:H.actualOutsideOpen):N₄ z.val=N (H.actualOrbitProjection z):=by
    have j:N₄ z.val=Real.exp (u (H.actualOrbitProjection z)):=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
    exact j.trans (Real.exp_log (rad _).2.2)
  have oldRadial(z:H.actualOutsideOpen):p₄ z.val=N₄ z.val:=(mag z).1.trans (nq z).symm
  have conjphase : Q=Complex.mk (Real.cos θ) (-Real.sin θ):=by
    have cq : c*Q=1:=by
      have e:=(rest_mass_actual_single_phase_normalizes_signed_charge Q).2
      rw [←phase] at e
      simpa only [extremal,Real.sqrt_one,Complex.ofReal_one] using e
    have cc:Complex.mk (Real.cos θ) (-Real.sin θ)*c=1:=by
      apply Complex.ext
      · change Real.cos θ*Real.cos θ-(-Real.sin θ)*Real.sin θ=1
        nlinarith only [Real.sin_sq_add_cos_sq θ]
      · change Real.cos θ*Real.sin θ+(-Real.sin θ)*Real.cos θ=0
        ring
    calc
      Q=(Complex.mk (Real.cos θ) (-Real.sin θ)*c)*Q:=by rw [cc,one_mul]
      _=Complex.mk (Real.cos θ) (-Real.sin θ):=by rw [mul_assoc,cq,mul_one]
  refine ⟨actualOrientedDual_on D.orientation H.g seed H.lorentz,?_,?_⟩
  · intro x hx v w
    let z:H.actualOutsideOpen:=⟨x,hx⟩
    have h:knActualIntrinsicComplexPairRead (H.F x,actualOrientedDual D.orientation H.g H.F x) v w=
      Q*knActualIntrinsicComplexPairRead (seed x,dual x) v w:=(mag z).2.2.2 v w
    rw [conjphase] at h
    have r:=congrArg Complex.re h
    change H.F x v w=Real.cos θ*seed x v w-(-Real.sin θ)*dual x v w at r
    rw [r]
    ring
  · intro z
    let x:=z.val
    let q:=H.actualOrbitProjection z
    let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N₄ x
    let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H C q) x
    let δ:=mpScale (N₄ x)
    let B:=rankOneInv (T x) ((1-δ) • (dt x).toLinearMap)
    let L:=1+(N₄ x)⁻¹
    have pos:0<N₄ x:=(nq z).symm ▸ (rad q).2.2
    have δp:0<δ:=by change 0<((1+N₄ x)^2)⁻¹;positivity
    have Upos:((1-knActualRawPhysicalMarkedErnst H D x)/2)≠0:=by
      have uv:((1-knActualRawPhysicalMarkedErnst H D x)/2)=(((1+N q)⁻¹:ℝ):ℂ):=(met z).2.2.1
      rw [uv]
      exact_mod_cast inv_ne_zero (show 1+N q≠0 by have h:0<N q:=(rad q).2.2;positivity)
    have pd:=kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator H D x z.property Upos
    have germ:p₄=ᶠ[𝓝 x]N₄:=by
      filter_upwards [H.actualOutside_isOpen.mem_nhds z.property] with y hy
      exact oldRadial ⟨y,hy⟩
    have gd:=germ.mfderiv_eq (I:=STModel) (I':=RModel)
    have pn:p₄ x=N₄ x:=oldRadial z
    have fa:=actual_MP_Maxwell_potential_full_fderiv id (p₄ x) (ContinuousLinearMap.id ℝ ℝ) (pn.symm ▸ pos) (hasFDerivAt_id _)
    have fj:=fa.hasMFDerivAt.comp x pd.hasMFDerivAt
    have der(v:TVec x):mfderiv STModel RModel f x v=δ*dN v:=by
      change mfderiv STModel RModel ((fun a:ℝ=>(1+(id a)⁻¹)⁻¹)∘p₄) x v=_
      rw [fj.mfderiv]
      let DP : TVec x →L[ℝ] ℝ := mfderiv STModel RModel p₄ x
      let DN : TVec x →L[ℝ] ℝ := dN
      have he : DP = DN := by
        have ht := gd
        change DP = (tangentSpaceCast RModel (N₄ x) (p₄ x)).toContinuousLinearMap.comp DN at ht
        exact ht.trans (ContinuousLinearMap.ext fun _=>rfl)
      change mpScale (p₄ x)*DP v=δ*DN v
      rw [he,pn]
    have tT:dt x (T x)=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss z
    obtain ⟨np,xp⟩:=actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T H D σ C u z q D.a⁻¹
    have fix(v:TVec x):dt x (B v)=δ*dt x v:= (static_rank_inverse_basic_forms (T x) (dt x).toLinearMap dN.toLinearMap tT np δ v).1
    have xd(v:TVec x):dX (B v)=dX v:=by
      change dX (v-((1-δ)*dt x v) • T x)=_
      rw [map_sub,map_smul,show dX (T x)=0 from xp,smul_zero,sub_zero]
    have cf:=actual_MP_metric_coefficients pos
    have tm:-(L⁻¹)^2= -δ*(N₄ x)^2:=cf.1.symm
    have sp:L^2*(N₄ x)^2=δ⁻¹:=by
      have factor : (1+(N₄ x)⁻¹)*(N₄ x)=1+N₄ x := by
        rw [add_mul,one_mul,inv_mul_cancel₀ pos.ne',add_comm]
      change (1+(N₄ x)⁻¹)^2*(N₄ x)^2=(((1+N₄ x)^2)⁻¹)⁻¹
      rw [inv_inv,←mul_pow,factor]
    intro v w
    change H.g x v w=δ⁻¹*(-(N₄ x)^2*dt x (B v)*dt x (B w)+endMatrixPair (C.metric q (C.chart q q)) (dX (B v)) (dX (B w))) ∧
      seed x v w=dN (B v)*dt x (B w)-dN (B w)*dt x (B v)
    constructor
    · have j:= (met z).2.2.2.2.2 v w
      change H.g x v w= -((1+(N q)⁻¹)⁻¹)^2*dt x v*dt x w+
        (1+(N q)⁻¹)^2*((N q)^2*g₀ x (v-dt x v • T x) (w-dt x w • T x)) at j
      have nqx:N q=N₄ x:=(nq z).symm
      have gh:g₀ x (v-dt x v • T x) (w-dt x w • T x)=endMatrixPair (C.metric q (C.chart q q)) (dX v) (dX w):=space z v w
      rw [nqx,gh] at j
      change H.g x v w= -(L⁻¹)^2*dt x v*dt x w+L^2*((N₄ x)^2*endMatrixPair (C.metric q (C.chart q q)) (dX v) (dX w)) at j
      rw [tm,←mul_assoc (L^2) ((N₄ x)^2) _,sp] at j
      rw [j,fix,fix,xd,xd]
      field_simp [δp.ne'] <;> ring
    · have a:=actual_MP_two_form_inverse (T x) (dt x).toLinearMap dN.toLinearMap tT np (N₄ x) v w
      change dN (B v)*dt x (B w)-dN (B w)*dt x (B v)=δ*(dN v*dt x w-dN w*dt x v) at a
      rw [a]
      let df : TVec x →L[ℝ] ℝ := mfderiv STModel RModel f x
      have hv : df v = δ*dN v := der v
      have hw : df w = δ*dN w := der w
      change df v*dt x w-dt x v*df w=_
      rw [hv,hw]
      ring

theorem kn_actual_the_genuine_radial_zero_and_extreme_charge_branch_classifies_the_full_original_exterior_with_all_its_true_signed_dyonic_fields_and_marked_ends_regardless_of_the_native_Hodge_chart_handedness
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let p₄:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let f:=fun z:M=>(1+(p₄ z)⁻¹)⁻¹
    let seed:MetricField M:=fun x=>
      let df:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel f x
      df.smulRight (dt x)-(dt x).smulRight df
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    let u:=fun q=>Real.log (N q)
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q) → (Complex.normSq Q=1 ∨ ∃q,G.X q=0 ∧ (V q).im=0) →
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C (fun q=>(σ q).val)
      (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    let height:=fun q=>Real.log (p q+N q)
    let a:=fun q y=>(N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p ∘ (C.chart q).symm) y
    restActualSpatialWrittenSmooth C N →
    (∀q y,y∈(C.chart q).target→HasFDerivAt (height ∘ (C.chart q).symm) (a q y) y) →
    (∀q y,y∈(C.chart q).target→actualRecoveryDensityLaplace (C.metric q) (height ∘ (C.chart q).symm) y=0) →
    ∀(pLip:NNReal),pLip<1 → LipschitzWith pLip (normOriginalRestHarmonicSpatialDisplacement D.u) →
    ∀(o:OrbitSpace H.flow H.outside)(Rout:ℝ),
    (∀b c x,x∈(C.chart b).source∩(C.chart c).source→ContDiffAt ℝ ∞ (C.transition b c) (C.chart b x)) →
    (∀b x,x∈(C.chart b).target→∀i j,C.metric b x i j=C.metric b x j i) →
    (∀b x,x∈(C.chart b).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric b x) v) →
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q)) →
    ∀{k:ℕ}{Ω:Type*}[TopologicalSpace Ω][CompactSpace Ω][Nonempty Ω]
      (ends:ActualRecoveryOriginalCylinderEnds C (fun q=>Real.exp (u q)) (C.chart o).symm Rout k Ω),
    ∀(e₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (r₀:ℝ),
    e₀.target={z|r₀<‖z‖} → (C.chart o=e₀ ∨ C.chart o=knActualReflectedPhysicalOrbitChart e₀) →
    (∀y∈e₀.target,(D.product (0,e₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) →
    ContMDiffOn NativeSpaceModel CutModel ∞ e₀.symm e₀.target →
    Complex.normSq Q=1 ∧
      (∀q y,y∈(C.chart q).target→HasFDerivAt (u ∘ (C.chart q).symm) (a q y) y ∧ actualRecoveryDensityLaplace (C.metric q) (u ∘ (C.chart q).symm) y=0) ∧
      ∃(P:MPCenters k)(Fwd:ChartDiffeo H.outside (MPregion P))(angle:ℝ)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
        (angle=θ ∨ angle= -θ) ∧ MatchesMPInAt H P D.a⁻¹ angle Fwd ∧ e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
        (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(N q)⁻¹) ∧
        (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
        (∀q t,Fwd.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧ ExteriorClassificationConclusion H:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt p₄ f seed c t Rc E₀ Z G K N u src preg zero gap axial phase ss ce ci cm height a ns dh lap pLip psmall shear o Rout tr sy po improved k Ω _ _ _ ends e₀ r₀ rawTar parity cut rawSmooth
  have npos(q):0<N q:=by
    have w:0≤N q:=(G.S q).lapse_nonneg
    by_contra! hn
    have nr:N q=0:=le_antisymm hn w
    have g:=(gap q).1
    rw [nr] at g
    nlinarith only [g,sq_pos_of_pos (gap q).2]
  have pn(q):p q=N q:=by
    have fac:(p q-N q)*(p q+N q)=0:=by nlinarith only [(gap q).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (add_pos (gap q).2 (npos q)).ne')
  have rads(q):(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q:=⟨(gap q).1,(gap q).2,npos q⟩
  have cls:=kn_actual_the_one_real_Dirac_slot_per_original_orbit_and_its_same_signed_ADM_charge_ratio_fix_the_exact_constant_norm_of_the_original_Killing_shift_and_axial_potential_and_both_branches H D mass r rc rp σ sec C θ 0 G K src preg zero (fun q=>by simpa only [zero_pow (by decide:2≠0)] using (gap q).1)
  have ext:Complex.normSq Q=1:=by
    rcases axial with h|⟨q₀,x₀,b₀⟩
    · exact h
    · have point:sq3 (G.X q₀)+(V q₀).im^2=1-(Real.sqrt (Complex.normSq Q))^2-(0:ℝ)^2:=(cls.2.2.1 q₀).2.2.2.2.1
      rw [x₀,b₀,Real.sq_sqrt (Complex.normSq_nonneg Q)] at point
      have h0:sq3 (0:Tangent)=0:=by simp [sq3,dot3]
      rw [h0] at point
      nlinarith only [point]
  have native:=kn_actual_the_same_double_zero_Dirac_branch_produces_the_whole_physical_premodel_rank_one_metric_Maxwell_and_rotation_book_in_its_own_registered_orbit_atlas_without_an_independent_old_tensor_or_electric_seed H D mass r rc rp σo σ os sec n un la C orient θ G K src preg zero rads ext phase ss ce ci cm
  have hlog(q):height q=Real.log 2+u q:=by
    change Real.log (p q+N q)=Real.log 2+Real.log (N q)
    rw [pn q,←two_mul,Real.log_mul (by norm_num: (2:ℝ)≠0) (npos q).ne']
  have us:∀b,ContDiffOn ℝ ∞ (u ∘ (C.chart b).symm) (C.chart b).target:=by
    intro b
    exact (ns b).log (fun y _=>(npos ((C.chart b).symm y)).ne')
  have jet(b y)(hy:y∈(C.chart b).target):HasFDerivAt (u ∘ (C.chart b).symm) (a b y) y:=by
    have e:(u ∘ (C.chart b).symm)=fun z=>(height ∘ (C.chart b).symm) z-Real.log 2:=by
      funext z
      show u ((C.chart b).symm z)=height ((C.chart b).symm z)-Real.log 2
      rw [hlog]
      ring
    rw [e]
    exact (dh b y hy).sub_const (Real.log 2)
  have harmonic(b y)(hy:y∈(C.chart b).target):actualRecoveryDensityLaplace (C.metric b) (u ∘ (C.chart b).symm) y=0:=by
    have grad(z)(hz:z∈(C.chart b).target):actualRecoveryGradient (C.metric b) (u ∘ (C.chart b).symm) z=
        actualRecoveryGradient (C.metric b) (height ∘ (C.chart b).symm) z:=by
      simp only [actualRecoveryGradient,(jet b z hz).fderiv,(dh b z hz).fderiv]
    calc
      _=actualRecoveryDensityLaplace (C.metric b) (height ∘ (C.chart b).symm) y:=by
        unfold actualRecoveryDensityLaplace
        apply Finset.sum_congr rfl
        intro i _
        have germ:(fun z=>actualHorizontalChartDensity (C.metric b) z*actualRecoveryGradient (C.metric b) (u ∘ (C.chart b).symm) z i)
            =ᶠ[𝓝 y] (fun z=>actualHorizontalChartDensity (C.metric b) z*actualRecoveryGradient (C.metric b) (height ∘ (C.chart b).symm) z i):=by
          filter_upwards [(C.chart b).open_target.mem_nhds hy] with z hz
          rw [grad z hz]
        rw [germ.fderiv_eq]
      _=0:=lap b y hy
  have cmp(q):ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q):=⟨(ce q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q)),(ci q).contMDiffAt ((C.chart q).open_target.mem_nhds ((C.chart q).map_source (C.memSource q)))⟩
  obtain ⟨P,Fwd,angle,e,ph,matchC,es,et,vals,lim,clock,_,classify⟩:=
    kn_actual_the_physical_static_original_ends_all_admit_the_same_dyonic_exterior_classification_when_their_Dirac_charts_use_either_raw_or_one_spatially_reflected_ADM_coordinates_without_reflecting_the_spacetime_Hodge
      H τ D pLip psmall shear C u o Rout e₀ r₀ rawTar parity cut us tr sy po harmonic improved ends σ sec seed
      (actualOrientedDual D.orientation H.g seed) native.1 θ native.2.1 native.2.2 cm cmp rawSmooth ss
  refine ⟨ext,fun b y hy=>⟨jet b y hy,harmonic b y hy⟩,P,Fwd,angle,e,ph,matchC,es,et,?_,lim,clock,classify⟩
  intro q
  exact (vals q).trans (congrArg (fun v:ℝ=>v⁻¹) (Real.exp_log (npos q)))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_double_zero_Dirac_branch_produces_the_whole_physical_premodel_rank_one_metric_Maxwell_and_rotation_book_in_its_own_registered_orbit_atlas_without_an_independent_old_tensor_or_electric_seed
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_radial_zero_and_extreme_charge_branch_classifies_the_full_original_exterior_with_all_its_true_signed_dyonic_fields_and_marked_ends_regardless_of_the_native_Hodge_chart_handedness
