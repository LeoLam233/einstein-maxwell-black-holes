import TOD2_C30R_ACTUAL_EACH_ORIGINAL_ZERO_DIRAC_ORBIT_FORCES_ITS_TRUE_SECTION_SHAPE_TO_VANISH_AND_THE_COVARIANT_JET_OF_ITS_GENUINE_STATIONARY_SHIFT_TO_BE_KILLING_IN_ITS_OWN_PHYSICAL_ORBIT_CHART_M194
import TOD2_C30R_ACTUAL_EVERY_GENUINE_SPACETIME_CELL_IN_THE_ORIGINAL_STATIONARY_SECTION_OWNS_BOTH_FULL_NATIVE_MAXWELL_TENSORS_AND_ITS_UNREDUCED_ERNST_EQUATIONS_BEFORE_ANY_ROUND_ENDPOINT_MODEL_M225
import TOD2_C30R_ACTUAL_THE_TRUE_COMPLEX_SECOND_MAXWELL_LAW_AND_ORIGINAL_KILLING_SHIFT_FORCE_THE_SAME_LOG_TO_BE_HARMONIC_AND_THE_SAME_CARTAN_DIRECTIONAL_SCALAR_TO_HAVE_ZERO_DERIVATIVE_BEFORE_ANY_ROUNDNESS_M201
import TOD2_C30R_ACTUAL_ONE_ORIGINAL_REGISTERED_ZERO_CURVATURE_SLOT_OVER_EACH_ORBIT_PAYS_THE_FULL_PHYSICAL_SPATIAL_TWO_FORM_ON_EVERY_SECTION_CHART_AND_THE_ENTIRE_CANONICAL_PRIMITIVE_IN_EACH_TRUE_STATIONARY_ROOM_M178
import TOD2_FORWARD_KN_ACTUAL_REAL_GAUSS_LAPSE_AND_POTENTIAL_SMOOTH_AT_THEIR_OWN_CENTERS_IN_THE_ORIGINAL_PHYSICAL_ATLAS_ARE_SMOOTH_ON_EVERY_WHOLE_NAT_HC347E8E56C_M113
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_SINGLE_HORIZONTAL_SPIN_MEASUREMENT_AND_THE_POSITIVE_RADIAL_BRANCH_PAY_BOTH_MAXWELL_LAWS_AND_THE_COMPLETE_PHYSICAL_ELECTRIC_WEDGE_IN_THE_SAME_OPEN_ROOM_M91
import TOD2_C30R_ACTUAL_THE_CARTAN_OBSERVABLE_IN_ONE_GENUINE_DIRAC_TETRAD_PER_ORIGINAL_ORBIT_IS_THE_SINGLE_INTRINSIC_SHIFT_CONTRACTION_AND_HAS_ITS_TRUE_READING_THROUGHOUT_EVERY_ORIGINAL_SECTION_CHART_M197
import TOD2_FORWARD_KN_ACTUAL_ONE_GOOD_SPACETIME_ADAPTED_REGISTRATION_PER_ORIGINAL_ORBIT_SUFFICES_FOR_A_SINGLE_AXIAL_CONSTANT_ON_THE_ENTIRE_CONNECTED_EXTERIOR_M61
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117

import TOD2_C30R_ACTUAL_ONE_TRUE_VANISHING_DIRAC_SHAPE_AT_EACH_ORBIT_MAKES_THE_GENUINE_SMOOTH_SHIFT_KILLING_THROUGHOUT_EVERY_FIXED_PHYSICAL_CHART_WITHOUT_AN_OFF_CENTER_FRAME_M224
import TOD2_C30R_ACTUAL_THE_ONE_ORIGINAL_ZERO_DIRAC_SLOT_PER_ORBIT_AND_ITS_EXPLICIT_PRIMITIVE_PAY_THE_GLOBAL_HARMONIC_LOG_AND_CONSTANT_TRUE_ROTATING_CARTAN_DRIFT_BEFORE_PARALLELISM_OR_ANY_END_MODEL_M233
import TOD2_C30R_ACTUAL_ONE_GENUINE_EUCLIDEAN_DEVELOPMENT_AND_THE_ORIGINAL_EINSTEIN_MAXWELL_CELL_FORCE_THE_FULL_NON_MP_LOGARITHMIC_HESSIAN_WITHOUT_MOVING_A_SPINOR_OR_FRAME_TO_THIS_CHART_M242
import TOD2_C30R_ACTUAL_PRE_ROUND_VANISHING_OF_THE_INTRINSIC_CARTAN_CONSTANT_FROM_THE_TRUE_ORIGINAL_DIRAC_FIELDS_ONE_SMALL_LAPSE_END_AND_THE_ACTUAL_TWO_WAY_DOC_WITHOUT_ANGULAR_AXES_OR_A_HESSIAN_M222
import integration_tod3.RestActualOriginalTruncatedSpinCore
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin

/-! C30R non-MP alternative.  The original two measured signed fluxes fix beta; no ratio on a model chart is supplied. One zero-cost Dirac mark per orbit pays the genuine original fields. A local improved spinor per orbit may live in any of the original chart labels. A single true conformal development places its Gram in every chosen electrovac room. Both non-MP cases give the parallel Hessian for the same physical logarithm on the full original exterior orbit. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse SpatialChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 22000000
local notation "E" => SpaceTimeModel

private theorem same_native_one_form_covariant_jet_from_a_germ {h g:SpatialCov2} {ξ ζ:SpaceModel→Tangent} {x:SpaceModel}
    (hh:h=ᶠ[𝓝 x]g) (hw:ξ=ᶠ[𝓝 x]ζ):actualRecoveryCovectorJet h ξ x=actualRecoveryCovectorJet g ζ x:=by
  have hv(j:Ix3):(fun y=>ξ y j)=ᶠ[𝓝 x](fun y=>ζ y j):=hw.mono (fun _ eq=>congrFun eq j)
  have dn(i j:Ix3):normCutSpatialPartial (fun y=>ξ y j) x i=normCutSpatialPartial (fun y=>ζ y j) x i:=
    congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (hv j).fderiv_eq
  ext i j
  change normCutSpatialPartial (fun y=>ξ y j) x i-(∑k:Ix3,actualNativeSpinGamma h i x k j*ξ x k)=
    normCutSpatialPartial (fun y=>ζ y j) x i-(∑k:Ix3,actualNativeSpinGamma g i x k j*ζ x k)
  rw [dn,actual_native_spin_Gamma_metric_germ hh i,hw.self_of_nhds]

private theorem native_original_Hessian_respects_the_two_physical_germs
    {h g:SpatialCov2} {u v:SpaceModel→ℝ} {x:SpaceModel} (hm:h=ᶠ[𝓝 x]g) (hv:u=ᶠ[𝓝 x]v):
    actualRecoveryCovariantHessian h u x=actualRecoveryCovariantHessian g v x:=by
  have dg:actualRecoveryLogDifferentialAxis u=ᶠ[𝓝 x]actualRecoveryLogDifferentialAxis v:=by
    have localh:∀ᶠ y in 𝓝 x,u=ᶠ[𝓝 y]v:=eventually_eventually_nhds.2 hv
    filter_upwards [localh] with y hy
    funext i
    exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) hy.fderiv_eq
  exact same_native_one_form_covariant_jet_from_a_germ hm dg

private theorem the_covariant_Hessian_zero_at_each_own_true_center_is_zero_on_the_whole_of_every_original_chart
    {B:Type*} [TopologicalSpace B] (C:ActualSpatialMetricAtlas B) (u:B→ℝ)
    (ov:∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q))
    (us:∀p,ContDiffOn ℝ ∞ (u∘(C.chart p).symm) (C.chart p).target)
    (sy:∀p y,y∈(C.chart p).target→∀i j,C.metric p y i j=C.metric p y j i)
    (own:∀p,actualRecoveryCovariantHessian (C.metric p) (u∘(C.chart p).symm) (C.chart p p)=0):
    ∀p z,z∈(C.chart p).target→actualRecoveryCovariantHessian (C.metric p) (u∘(C.chart p).symm) z=0:=by
  intro p z hz
  let e:=C.chart p
  let q:=e.symm z
  let f:=C.transition p q
  let U:=C.spinOverlap p q
  let J:=actualChartJacobian f
  have inU:z∈U:=⟨hz,C.memSource q⟩
  have tgt:MapsTo f U (C.chart q).target:=fun _ hy=>(C.chart q).map_source hy.2
  have target:=tgt inU
  have transfer(y:SpaceModel)(hy:y∈U):J y=actualNativeSpatialJacobian f y:=by
    have fd:DifferentiableAt ℝ f y:=(((ov p q) y hy).contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
    ext i j
    change actualChartJacobian f y i j=actualSpatialTransferMatrix (fderiv ℝ f y) i j
    rw [actual_axis_jacobian f y fd,actual_spatial_transfer_axis]
  have hg:C.metric p=ᶠ[𝓝 z]actualCoordinatePull f (C.metric q):=by
    filter_upwards [U.isOpen.eventually_mem inU] with y hy
    let v:=e.symm y
    have hb:v∈(C.chart p).source∩(C.chart q).source:=⟨e.map_target hy.1,hy.2⟩
    have hs:=C.metricTransition p q v hb
    have ee:e v=y:=e.right_inv hy.1
    rw [ee] at hs
    change C.metric p y=(J y).transpose*C.metric q (f y)*J y
    rw [transfer y hy]
    exact hs
  have hu:(u∘e.symm)=ᶠ[𝓝 z]((u∘(C.chart q).symm)∘f):=by
    filter_upwards [U.isOpen.eventually_mem inU] with y hy
    change u (e.symm y)=u ((C.chart q).symm ((C.chart q) (e.symm y)))
    rw [(C.chart q).left_inv hy.2]
  have ju:IsUnit (J z).det:=by
    have d:=congrArg Matrix.det hg.self_of_nhds
    change (C.metric p z).det=((J z).transpose*C.metric q (f z)*J z).det at d
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at d
    apply isUnit_iff_ne_zero.mpr
    intro bad
    rw [bad,zero_mul,mul_zero] at d
    exact (C.metricPositive p z hz).ne' d
  have hess:=actual_recovery_covariant_original_Hessian_same_real_chart (C.metric q) f (u∘(C.chart q).symm) U (C.chart q).target U.isOpen (C.chart q).open_target z inU (ov p q) tgt (us q) ju
    (((C.chart q).open_target.eventually_mem target).mono fun y hy=>Matrix.ext (fun i j=>sy q y hy j i))
    (isUnit_iff_ne_zero.mpr (C.metricPositive q _ target).ne')
    (fun i j=>((C.metricSmooth q i j).contDiffAt ((C.chart q).open_target.mem_nhds target)).differentiableAt (by simp))
  calc
    _=actualRecoveryCovariantHessian (actualCoordinatePull f (C.metric q)) ((u∘(C.chart q).symm)∘f) z:=native_original_Hessian_respects_the_two_physical_germs hg hu
    _=(J z).transpose*actualRecoveryCovariantHessian (C.metric q) (u∘(C.chart q).symm) (f z)*J z:=hess
    _=0:=by
      change (J z).transpose*actualRecoveryCovariantHessian (C.metric q) (u∘(C.chart q).symm) (C.chart q q)*J z=0
      rw [own,Matrix.mul_zero,Matrix.zero_mul]

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_non_MP_alternative_of_the_same_two_original_sections_and_the_actual_zero_Dirac_book_produces_one_conformal_development_and_the_full_parallel_electric_Hessian_in_every_original_physical_room
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ d:ℝ) (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K₀ q) (Ef q) (X q) (db q) (b₀ q))
    (zero:∀q,defectQuadratic (S₀ q)=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    let u:=fun q=>Real.log (p q+N q)
    let a:=fun q=>dot3 (Ef q) (X q)
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    (1-β^2-d^2≠0 ∨ 0<d) →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) → (∀q,0<N q) →
    (∀q,0<p q+N q ∧ p q^2-N q^2=d^2) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q z,z∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q z) v) →
    (∀q,actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=N q • Ef q) →
    (∀q,let e:=C.chart q
      ContDiffAt ℝ ∞ (p∘e.symm) (e q) ∧ ContDiffAt ℝ ∞ (N∘e.symm) (e q)) →
    (∀q,0<p q) → (∃B:ℝ,0≤B ∧ ∀q,N q≤1→sq3 (Ef q)≤B) →
    (∃inner:ℕ→OrbitSpace H.flow H.outside,Tendsto (N∘inner) atTop (𝓝 0)) →
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q)) →
    (∀q,a q=0) ∧ ∃Y:OrbitSpace H.flow H.outside→SpaceModel,IsLocalHomeomorph Y ∧
      ∀q z,z∈(C.chart q).target →
        ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) z ∧
        (actualNativeSpatialJacobian (Y∘(C.chart q).symm) z).transpose*
           actualNativeSpatialJacobian (Y∘(C.chart q).symm) z=(Real.exp (u ((C.chart q).symm z)))^2 • C.metric q z ∧
        actualRecoveryCovariantHessian (C.metric q) (u∘(C.chart q).symm) z=0:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:LocallyPathConnectedSpace (OrbitSpace H.flow H.outside):=ChartedSpace.locallyPathConnectedSpace SpaceModel _
  let _:SimplyConnectedSpace (OrbitSpace H.flow H.outside):=rest_mass_actual_original_B_simply_connected H τ D
  intro κ met N p u a far Qe Qm charge β phase nonMP ss ec ei unit orth np gap cm pos dp smooth positive bounded small patch
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  have center(q:OrbitSpace H.flow H.outside):∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) v:=
    pos q _ ((C.chart q).map_source (C.memSource q))
  have ps:=kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates C ec ei p (fun q=>(smooth q).1)
  have ns:=kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates C ec ei N (fun q=>(smooth q).2)
  have us:∀q,ContDiffOn ℝ ∞ (u∘(C.chart q).symm) (C.chart q).target:=fun q=>
    ((ps q).add (ns q)).log (fun z _=>(gap ((C.chart q).symm z)).1.ne')
  have jet(q:OrbitSpace H.flow H.outside):
      let e:=C.chart q
      HasFDerivAt (u∘e.symm) ((N q)⁻¹ • fderiv ℝ (p∘e.symm) (e q)) (e q):=by
    intro e
    have h:e.symm (e q)=q:=e.left_inv (C.memSource q)
    have pz:=((smooth q).1).differentiableAt (by simp)
    have nz:=((smooth q).2).differentiableAt (by simp)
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
    (kn_actual_the_Cartan_quantity_measured_in_the_one_chosen_true_Dirac_frame_at_each_original_orbit_is_literally_the_intrinsic_axial_scalar_of_the_same_section_and_is_its_actual_native_shift_contraction_on_the_entire_target_of_every_other_chart H D σ sec ν C θ S₀ K₀ Ef X db b₀ source ss ec ei unit orth np center dp jet us).2
  have erased(q:OrbitSpace H.flow H.outside):(S₀ q).E₁=0 ∧ (S₀ q).B₁=0 ∧ (S₀ q).magnetic=0:=by
    obtain ⟨_,k,l,_,m⟩:=actual_zero_defect_fields (S₀ q) (zero q)
    exact ⟨k,l,m⟩
  have cz:=kn_actual_the_full_physical_horizontal_curvature_on_the_true_section_vanishes_in_every_source_chart_when_its_own_genuine_Dirac_curvature_row_vanishes_at_each_original_orbit H D σo σ os sec n un la C orient θ
    (fun q=>⟨S₀ q,K₀ q,Ef q,X q,db q,b₀ q,source q,(actual_zero_defect_fields (S₀ q) (zero q)).2.2.2.1⟩) ss (fun q=>⟨ec q,ei q⟩)
  have drift:∀q,a q=0:=by
    have const:∀q q₀,a q=a q₀:=(kn_actual_the_same_original_Dirac_book_and_its_true_primitive_in_an_original_section_chart_per_orbit_force_harmonicity_and_one_constant_Cartan_drift_everywhere_before_any_Hessian_or_end_model H D σo σ os sec n un la ν C orient θ d S₀ K₀ Ef X db b₀ source zero ss ec ei unit orth np gap cm pos dp smooth).2.2
    intro q
    exact kn_actual_on_the_true_original_DOC_the_constant_measured_Cartan_drift_of_its_one_Dirac_field_vanishes_already_before_round_development_using_only_a_small_lapse_end_and_bounded_electric_field_in_the_low_region H D mass σ sec ν C θ d (a q) S₀ K₀ Ef X db b₀ source ss ec ei unit orth np positive (fun b=>(gap b).2) center dp (fun b=>const b q) bounded small
  have overlap(i j):ContDiffOn ℝ ∞ (C.transition i j) (C.spinOverlap i j):=by
    intro y hy
    have hj:(C.chart i).symm y∈(C.chart j).source:=hy.2
    have f:=((ei i) y hy.1).contMDiffAt ((C.chart i).open_target.mem_nhds hy.1)
    have g:=((ec j) _ hj).contMDiffAt ((C.chart j).open_source.mem_nhds hj)
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp y f)).contDiffWithinAt
  have otr(i j x)(hx:x∈(C.chart i).source∩(C.chart j).source):ContDiffAt ℝ ∞ (C.transition i j) (C.chart i x):=by
    have y:(C.chart i) x∈C.spinOverlap i j:=⟨(C.chart i).map_source hx.1,by change (C.chart i).symm ((C.chart i) x)∈(C.chart j).source; rw [(C.chart i).left_inv hx.1]; exact hx.2⟩
    exact ((overlap i j) _ y).contDiffAt ((C.spinOverlap i j).isOpen.mem_nhds y)
  have sy(x:M)(u v:TVec x):met x u v=met x v u:=by
    let T:=D.a⁻¹ • H.T x
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let d:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))
    let L:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g x) T dt d) d
    change d*H.g x (L u) (L v)=d*H.g x (L v) (L u)
    exact congrArg (fun b:ℝ=>d*b) (actualMetric_symmetry H.g H.lorentz x (show TVec x from L u) (show TVec x from L v))
  have sym(q z)(_hz:z∈(C.chart q).target):(C.metric q z).transpose=C.metric q z:=by
    ext i j
    change C.metric q z j i=C.metric q z i j
    rw [cm]
    exact sy _ _ _
  have symread(q y)(hy:y∈(C.chart q).target)(i j:Ix3):C.metric q y i j=C.metric q y j i:=
    congrArg (fun A:M3=>A j i) (sym q y hy)
  obtain ⟨Y,Yloc,Yg⟩:=actual_recovery_one_original_development_from_local_improved_limits C u us otr symread pos patch ((Classical.choose small) 0)
  have fixed:=kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen
    H D σo σ os sec n un la C orient θ S₀ K₀ Ef X db b₀ source zero ss ec ei cm center
  have ratio:∀x∈H.outside,knActualOriginalChargeRatioAt H D (Complex.mk (Real.cos θ) (Real.sin θ)) x=(β:ℂ):=
    (kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event H τ D mass s sc sp θ σ sec C S₀ K₀ Ef X db b₀ source (fun q=>⟨(erased q).1,(erased q).2.1⟩)).2 phase
  let α:=D.a⁻¹
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let av:OrbitSpace H.flow H.outside→E:=fun q=>ν q
  let normal:H.actualOutsideOpen→E:=fun z=>av (H.actualOrbitProjection z)
  let η:(z:M)→TVec z:=actualRecoveryExtendDOC H (0:E) normal
  have en(z:OrbitSpace H.flow H.outside):η (κ z)=ν z:=
    (actual_recovery_extended_DOC_read_on_its_physical_source H (0:E) normal (σ z)).trans (congrArg av (sec z))
  have un₀(z:OrbitSpace H.flow H.outside):met (κ z) (η (κ z)) (η (κ z))= -1:=by rw [en];exact unit z
  have or₀(z:OrbitSpace H.flow H.outside)(v:TangentSpace CutModel z):met (κ z) (η (κ z)) (mfderiv CutModel STModel κ z v)=0:=by rw [en];exact orth z v
  have pos₀(z:OrbitSpace H.flow H.outside):0< -met (κ z) (η (κ z)) (α • H.T (κ z)):=by rw [en];exact np z
  have measurements(q:OrbitSpace H.flow H.outside):actualRecoveryCovariantHessian (C.metric q) (u∘(C.chart q).symm) (C.chart q q)=0:=by
    let e:=C.chart q
    let x:=e q
    let v:=restTimeWrittenSlice 0
    let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ j
    let U:=originalU Er
    let δ:=registeredAngleD U (Real.pi/2)
    let p₀:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    let F:=actualRecoveryNativeOriginalComplexTensor j T (actualOrientedDual D.orientation H.g T)
    obtain ⟨B,bq,scope,_,read,orig,safe,_,rows⟩:=kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections H D σo σ os sec n un la C q θ ss (ec q) (ei q) (orient q) (cm q)
    let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*B.originalPhi (fun z=>α*D.electric z) (fun z=>α*D.magnetic z) z
    let K:=B.originalCorrected (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let w:=actualRecoveryNativeGaugeFromOldMetric B.metric δ
    have base(z:SpaceModel)(hz:v z∈B.dom)(i l:Ix3):realExteriorChart w (v z) i.succ l.succ=(registeredPrimitiveTheta U K 0 (v z) i.succ l.succ).re:=by
      have target:z∈e.target:=by
        have htarget:restActualGraphProjection (restTimeWrittenSlice 0 z)∈e.target:=scope hz
        rwa [rest_actual_graph_projection_slice] at htarget
      have zc:actualRecoveryPrescribedNativeSpatialCurvature w U K (v z) i l=0:=
        ((rows z hz).2.1 i l).symm.trans (congrArg (fun A:M3=>A i l) (cz e (ei q) z target))
      exact sub_eq_zero.mp zc
    obtain ⟨ws,_,all⟩:=kn_actual_the_genuine_original_stationary_room_transports_its_entire_zero_clock_spatial_primitive_measurement_to_all_times_and_all_sixteen_components_without_a_second_curvature_read B.dom B.metric Er Φ F K orig safe base
    let GB:=registeredAngleMetric B.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric B.metric δ) (Real.pi/2)
    let h:=fun z:SpaceModel=>restMassPhysicalSpatialBlock GB (v z)
    let r₁:=fun (z:SpaceModel)(i:Ix3)=>GB (v z) 0 i.succ
    let Xr:=fun z:SpaceModel=>(actualRecoveryTrueProductShift GB (v z)).ofLp
    let Nr:=fun z:SpaceModel=>restMassTrueGraphLapse GB (v z)
    let ℓ:=fun z:SpaceModel=>Real.log (p₀ (v z)+Nr z)
    obtain ⟨r,rp,_,ball,sub,src,props⟩:=
      kn_actual_the_same_original_zero_Dirac_book_places_both_complete_native_Maxwell_fields_on_each_true_spacetime_cell_with_the_first_field_zero_and_the_second_pure_electric_on_every_time_slice H D σo σ os sec n un la C orient θ S₀ K₀ Ef X db b₀ source erased ss ec ei q B bq read
    let Ω:=actualAffineTimeCell x r
    let O:=v ⁻¹' Ω
    have op:IsOpen O:=(actual_affineTimeCell_geometry x r rp).1.preimage (show Continuous v from continuous_iff_continuousAt.mpr (fun z=>(rest_time_written_slice_hasFDerivAt 0 z).continuousAt))
    have hx:x∈O:=by
      change (actualAxisRepack (v x)).1∈Ioo (-r) r ∧ (actualAxisRepack (v x)).2∈Metric.ball x r
      change (v x) 0∈Ioo (-r) r ∧ restActualGraphProjection (v x)∈Metric.ball x r
      rw [show (v x) 0=0 from (rest_time_written_slice_reads 0 x 0).1,rest_actual_graph_projection_slice]
      exact ⟨⟨neg_lt_zero.mpr rp,rp⟩,Metric.mem_ball_self rp⟩
    have target(z:SpaceModel)(hz:z∈O):z∈e.target:=by
      have h:restActualGraphProjection (v z)∈Metric.ball x r:=hz.2
      rw [rest_actual_graph_projection_slice] at h
      exact ball h
    have same(z:SpaceModel)(hz:z∈O):C.metric q z=h z ∧ ξ q z=r₁ z:=by
      have vslots:=rows z (sub hz)
      exact ⟨vslots.1,funext vslots.2.2.2⟩
    have hp(z:SpaceModel)(hz:z∈O):∀w:Tangent,w≠0→0<spinPhysicalQuadratic (h z) w:=by
      rw [←(same z hz).1];exact pos q z (target z hz)
    have nv(z:SpaceModel)(hz:z∈O):Nr z=N (e.symm z):=by
      have l:Nr z= -met (κ (e.symm z)) (η (κ (e.symm z))) (α • H.T (κ (e.symm z))):=
        (kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart H D σ sec η e ss (ec q) (ei q) un₀ or₀ pos₀ _ B read Φ F K orig safe z (target z hz) (sub hz) (hp z hz)).1
      rw [en] at l;exact l
    have pv(z:SpaceModel)(hz:z∈O):p₀ (v z)=p (e.symm z):=by
      have proj:restActualGraphProjection (v z)∈e.target:=by rw [rest_actual_graph_projection_slice];exact target z hz
      have sc:MDifferentiableAt NativeSpaceTimeModel STModel j (v z):=((kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e (v z) ss (ei q) proj).1.mdifferentiableAt (by simp))
      have whereIs:j (v z)=κ (e.symm z):=(kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e z sc).1
      have val:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (σ (e.symm z))
      rw [sec] at val
      change -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (j (v z)))).re=p (e.symm z)
      rw [whereIs];exact val.symm
    have gap'(z:SpaceModel)(hz:z∈O):0<p₀ (v z)+Nr z ∧ (p₀ (v z))^2-(Nr z)^2=d^2:=by rw [pv z hz,nv z hz];exact gap _
    have logeq(z:SpaceModel)(hz:z∈O):(u∘e.symm) z=ℓ z:=by change Real.log (p (e.symm z)+N (e.symm z))=Real.log (p₀ (v z)+Nr z);rw [pv z hz,nv z hz]
    have gd(z:SpaceModel)(hz:z∈O):actualRecoveryLogDifferentialAxis (u∘e.symm) z=actualRecoveryLogDifferentialAxis ℓ z:=by
      have gg:(u∘e.symm)=ᶠ[𝓝 z]ℓ:=(op.eventually_mem hz).mono logeq
      funext i
      exact congrArg (fun A:SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i)) gg.fderiv_eq
    have tang(z:SpaceModel)(hz:z∈O):actualRecoveryCovectorJet h r₁ z+(actualRecoveryCovectorJet h r₁ z).transpose=0:=by
      have cg:(C.metric q)=ᶠ[𝓝 z]h:=(op.eventually_mem hz).mono (fun w hw=>(same w hw).1)
      have rg:ξ q=ᶠ[𝓝 z]r₁:=(op.eventually_mem hz).mono (fun w hw=>(same w hw).2)
      rw [←same_native_one_form_covariant_jet_from_a_germ cg rg]
      exact (fixed q z (target z hz)).2
    have twist(z:SpaceModel)(hz:z∈O):actualRecoveryAxialElectricRead ℓ Xr z=0:=by
      obtain ⟨con,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω B.metric Er Φ F K src (fun z hz=>(props z hz).1) (v z) hz (hp z hz)
      have low:r₁ z=(h z).mulVec (Xr z):=funext (fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node GB (v z) con lor sy (hp z hz) i)
      have symm(i j:Ix3):h z i j=h z j i:=congrArg (fun m:FourMatrix=>m j.succ i.succ) sy
      have raised:actualNativeRaiseCovector (C.metric q) (ξ q) z=Xr z:=by
        change (C.metric q z)⁻¹ *ᵥ (ξ q z)=_
        rw [(same z hz).1,(same z hz).2,low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit (h z) symm (hp z hz)),Matrix.one_mulVec]
      have a0:=drift (e.symm z)
      change (a∘e.symm) z=0 at a0
      rw [frame q (target z hz)] at a0
      unfold actualRecoveryAxialElectricRead at a0 ⊢
      rwa [gd z hz,raised] at a0
    let Yq:=Y∘e.symm
    have Ys:ContDiffOn ℝ ∞ Yq O:=fun z hz=>(Yg q z (target z hz)).1.contDiffWithinAt
    have gram(z:SpaceModel)(hz:z∈O):
        (actualNativeSpatialJacobian Yq z).transpose*actualNativeSpatialJacobian Yq z=actualRecoveryMetric h ℓ z:=by
      have data:=(Yg q z (target z hz)).2
      change (actualNativeSpatialJacobian Yq z).transpose*actualNativeSpatialJacobian Yq z=(Real.exp ((u∘e.symm) z))^2 • C.metric q z at data
      change (actualNativeSpatialJacobian Yq z).transpose*actualNativeSpatialJacobian Yq z=(Real.exp (ℓ z))^2 • h z
      rwa [logeq z hz,(same z hz).1] at data
    have readcharge(z:SpaceModel)(_hz:z∈O):Complex.normSq (Φ (v z)/U (v z))=β^2:=by
      let c:=Complex.mk (Real.cos θ) (Real.sin θ)
      have old:Φ (v z)=c*knActualOriginalCoulombPotentialAt H D (j (v z)):=by
        change c*Complex.mk (α*D.electric (B.read (v z)).val) (α*D.magnetic (B.read (v z)).val)=c*knActualOriginalCoulombPotentialAt H D (j (v z))
        rw [read];rfl
      have loc:j (v z)∈H.outside:=(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α (v z)).property
      have measured:=ratio (j (v z)) loc
      have eq:Φ (v z)/U (v z)=(β:ℂ):=by rw [old];exact measured
      rw [eq]
      change β*β+0*0=β^2
      ring
    have physical:=kn_actual_the_true_non_MP_Einstein_Maxwell_equations_in_any_given_original_electrovac_cell_and_the_same_Euclidean_development_of_its_conformal_metric_force_its_logarithmic_Hessian_without_moving_a_spinor_to_this_chart Ω B.metric Er Φ F K src (fun z hz=>(props z hz).1) 0 β d hp (fun z hz=>(gap' z hz).1) (fun z hz=>⟨readcharge z hz,(gap' z hz).2⟩) nonMP tang (fun _=>twist) (fun z hz=>(props _ hz).2.2) (fun z hz=>(props _ hz).2.1) (fun i=>(ws i).mono sub) (fun z hz=>all z (sub hz)) Yq Ys gram x hx
    exact (native_original_Hessian_respects_the_two_physical_germs ((op.eventually_mem hx).mono (fun z hz=>(same z hz).1)) ((op.eventually_mem hx).mono logeq)).trans physical
  have every:=the_covariant_Hessian_zero_at_each_own_true_center_is_zero_on_the_whole_of_every_original_chart C u overlap us symread measurements
  refine ⟨drift,Y,Yloc,?_⟩
  intro q z hz
  exact ⟨(Yg q z hz).1,(Yg q z hz).2,every q z hz⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_non_MP_alternative_of_the_same_two_original_sections_and_the_actual_zero_Dirac_book_produces_one_conformal_development_and_the_full_parallel_electric_Hessian_in_every_original_physical_room
