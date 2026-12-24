import TOD2_C30R_ACTUAL_ONE_ORIGINAL_REGISTERED_ZERO_CURVATURE_SLOT_OVER_EACH_ORBIT_PAYS_THE_FULL_PHYSICAL_SPATIAL_TWO_FORM_ON_EVERY_SECTION_CHART_AND_THE_ENTIRE_CANONICAL_PRIMITIVE_IN_EACH_TRUE_STATIONARY_ROOM_M178
import TOD2_C30R_ACTUAL_EACH_ORIGINAL_ZERO_DIRAC_ORBIT_FORCES_ITS_TRUE_SECTION_SHAPE_TO_VANISH_AND_THE_COVARIANT_JET_OF_ITS_GENUINE_STATIONARY_SHIFT_TO_BE_KILLING_IN_ITS_OWN_PHYSICAL_ORBIT_CHART_M194
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_POSITIVE_PHYSICAL_SECTION_CHART_AND_ITS_TWO_ORIGINAL_SLICES_GENERATE_NATIVE_REGULARITY_OF_BOTH_GLOBAL_DIRAC_HD11D42040F_M110
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_PHYSICAL_SPACETIME_SHIFT_ONE_FORM_PULLED_TO_THE_GENUINE_GRAPH_AUTOMATICALLY_GLUES_THE_AXIAL_SCALAR_ACROSS_ALL_ORIGINAL_SPATIAL_CHARTS_M62
import integration_tod3.RecoveryActualNativeCovectorHessianPull

/-! A zero original Dirac mark at each point makes the physical stationary
one-form Killing on *each entire fixed section chart*, not just in the
moving chart of each point. For the real nonlinear chart transition the
second derivative of the coordinate change in the ordinary derivative of
the one-form cancels against the Christoffel term for the same metric. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic StationaryTransform StationaryRicci StationaryRotation ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000
local notation "E" => SpaceTimeModel

private theorem actual_original_native_covector_jet_reads_only_its_own_metric_and_one_form_germs
    {h g:SpatialCov2} {r ξ:SpaceModel→Tangent} {x:SpaceModel}
    (hm:h=ᶠ[𝓝 x]g) (hr:r=ᶠ[𝓝 x]ξ):actualRecoveryCovectorJet h r x=actualRecoveryCovectorJet g ξ x:=by
  have hv(j:Ix3):(fun y=>r y j)=ᶠ[𝓝 x](fun y=>ξ y j):=hr.mono (fun _ eq=>congrFun eq j)
  have d(i j:Ix3):normCutSpatialPartial (fun y=>r y j) x i=normCutSpatialPartial (fun y=>ξ y j) x i:=
    congrArg (fun D:SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i)) (hv j).fderiv_eq
  ext i j
  change normCutSpatialPartial (fun y=>r y j) x i-(∑a:Ix3,actualNativeSpinGamma h i x a j*r x a)=
    normCutSpatialPartial (fun y=>ξ y j) x i-(∑a:Ix3,actualNativeSpinGamma g i x a j*ξ x a)
  rw [d,actual_native_spin_Gamma_metric_germ hm i,hr.self_of_nhds]

theorem kn_actual_each_genuine_centered_Killing_one_form_jet_is_the_full_nonlinear_covariant_jet_on_every_physical_chart_target_and_is_smooth_there
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (ξ:Y→SpaceModel→Tangent)
    (ov:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (cov:ActualRecoveryGenuineSpatialCovector A ξ)
    (symm:∀p z,z∈(A.chart p).target→(A.metric p z).transpose=A.metric p z)
    (smooth:∀q i,ContDiffAt ℝ ∞ (fun z=>ξ q z i) (A.chart q q))
    (own:∀q,let K:=actualRecoveryCovectorJet (A.metric q) (ξ q) (A.chart q q); K+K.transpose=0):
    ∀p z,z∈(A.chart p).target →
      (∀i,ContDiffAt ℝ ∞ (fun y=>ξ p y i) z) ∧
      let K:=actualRecoveryCovectorJet (A.metric p) (ξ p) z
      K+K.transpose=0:=by
  intro p z hz
  let e:=A.chart p
  let q:=e.symm z
  let f:=A.transition p q
  let U:=A.spinOverlap p q
  let J:=SpatialChartCovariance.actualChartJacobian f
  have inU:z∈U:=⟨hz,A.memSource q⟩
  have near:(U:Set SpaceModel)∈𝓝 z:=U.isOpen.mem_nhds inU
  have fc:ContDiffAt ℝ ∞ f z:=((ov p q) z inU).contDiffAt near
  have target:f z∈(A.chart q).target:=(A.chart q).map_source (A.memSource q)
  have compare(y:SpaceModel)(hy:y∈U):J y=actualNativeSpatialJacobian f y:=by
    have fd:DifferentiableAt ℝ f y:=(((ov p q) y hy).contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
    ext a b
    change SpatialChartCovariance.actualChartJacobian f y a b=actualSpatialTransferMatrix (fderiv ℝ f y) a b
    rw [SpatialChartCovariance.actual_axis_jacobian f y fd,actual_spatial_transfer_axis]
  have same(y:SpaceModel)(hy:y∈U):
      A.metric p y=SpatialChartCovariance.actualCoordinatePull f (A.metric q) y ∧
      ξ p y=actualRecoveryCovectorPull f (ξ q) y:=by
    let w:=e.symm y
    have inBoth:w∈(A.chart p).source∩(A.chart q).source:=⟨e.map_target hy.1,hy.2⟩
    have ez:e w=y:=e.right_inv hy.1
    have hm:=A.metricTransition p q w inBoth
    have hr:=cov p q w inBoth
    rw [ez] at hm hr
    change A.metric p y=(J y).transpose*A.metric q (f y)*J y ∧ ξ p y=(J y).transpose.mulVec (ξ q (f y))
    rw [compare y hy]
    exact ⟨hm,hr⟩
  have hg:A.metric p=ᶠ[𝓝 z]SpatialChartCovariance.actualCoordinatePull f (A.metric q):=
    (U.isOpen.eventually_mem inU).mono (fun y hy=>(same y hy).1)
  have hr:ξ p=ᶠ[𝓝 z]actualRecoveryCovectorPull f (ξ q):=(U.isOpen.eventually_mem inU).mono (fun y hy=>(same y hy).2)
  have ju:IsUnit (J z).det:=by
    have v:=congrArg Matrix.det hg.self_of_nhds
    change (A.metric p z).det=((J z).transpose*A.metric q (f z)*J z).det at v
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at v
    apply isUnit_iff_ne_zero.mpr
    intro j0
    rw [j0,zero_mul,mul_zero] at v
    exact (A.metricPositive p z hz).ne' v
  have jsm(i k:Ix3):ContDiffAt ℝ ∞ (fun y=>actualNativeSpatialJacobian f y i k) z:=by
    let pr:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
    have v:ContDiffAt ℝ ∞ (fun y=>(fderiv ℝ f y) (endUnitAxis k)) z:=(fc.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have s:ContDiffAt ℝ ∞ (fun y=>pr ((fderiv ℝ f y) (endUnitAxis k))) z:=pr.contDiff.contDiffAt.comp z v
    exact s.congr_of_eventuallyEq (Eventually.of_forall (fun y=>actual_spatial_transfer_axis (fderiv ℝ f y) i k))
  have native(i:Ix3):ContDiffAt ℝ ∞ (fun y=>ξ q y i) (f z):=smooth q i
  have readSmooth(i:Ix3):ContDiffAt ℝ ∞ (fun y=>ξ p y i) z:=by
    have sm:ContDiffAt ℝ ∞ (fun y=>((actualNativeSpatialJacobian f y).transpose.mulVec (ξ q (f y))) i) z:=by
      change ContDiffAt ℝ ∞ (fun y=>∑k:Ix3,actualNativeSpatialJacobian f y k i*ξ q (f y) k) z
      exact ContDiffAt.sum (fun k _=>(jsm k i).mul ((native k).comp z fc))
    apply sm.congr_of_eventuallyEq
    filter_upwards [near] with y hy
    have h:=congrFun (same y hy).2 i
    change ξ p y i=((J y).transpose.mulVec (ξ q (f y))) i at h
    rwa [compare y hy] at h
  let K:=actualRecoveryCovectorJet (A.metric q) (ξ q) (f z)
  have sk:K+K.transpose=0:=own q
  have reached:=actual_recovery_covariant_real_one_form_jet_pulls (A.metric q) f (ξ q) z (fc.of_le (by simp)) ju
    (((A.chart q).open_target.eventually_mem target).mono (fun y hy=>symm q y hy))
    (isUnit_iff_ne_zero.mpr (A.metricPositive q _ target).ne')
    (fun i j=>((A.metricSmooth q i j).contDiffAt ((A.chart q).open_target.mem_nhds target)).differentiableAt (by simp))
    (fun i=>(native i).differentiableAt (by simp))
  have full:actualRecoveryCovectorJet (A.metric p) (ξ p) z=(J z).transpose*K*J z:=
    (actual_original_native_covector_jet_reads_only_its_own_metric_and_one_form_germs hg hr).trans reached
  refine ⟨readSmooth,?_⟩
  change actualRecoveryCovectorJet (A.metric p) (ξ p) z+(actualRecoveryCovectorJet (A.metric p) (ξ p) z).transpose=0
  rw [full]
  calc
    _=(J z).transpose*(K+K.transpose)*J z:=by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    _=0:=by rw [sk,Matrix.mul_zero,Matrix.zero_mul]

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q))
    (zero:∀q,defectQuadratic (S₀ q)=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ξ:=knActualOriginalSectionCovector C κ (fun x=>met x (D.a⁻¹ • H.T x))
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) v) →
    ∀q y,y∈(C.chart q).target →
      (∀i,ContDiffAt ℝ ∞ (fun z=>ξ q z i) y) ∧
      let K₁:=actualRecoveryCovectorJet (C.metric q) (ξ q) y; K₁+K₁.transpose=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met ξ ss ec ei cm pos
  have overlap(i j):ContDiffOn ℝ ∞ (C.transition i j) (C.spinOverlap i j):=by
    intro y hy
    have hj:(C.chart i).symm y∈(C.chart j).source:=hy.2
    have f:=((ei i) y hy.1).contMDiffAt ((C.chart i).open_target.mem_nhds hy.1)
    have g:=((ec j) _ hj).contMDiffAt ((C.chart j).open_source.mem_nhds hj)
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp y f)).contDiffWithinAt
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
  have ck(q z)(hz:z∈(C.chart q).target):MDifferentiableAt CutModel STModel (κ∘(C.chart q).symm) z:=by
    have c:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
    exact (c.contMDiffAt.comp z ((ei q).contMDiffAt ((C.chart q).open_target.mem_nhds hz))).mdifferentiableAt (by simp)
  have cv:=kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom C κ (fun z=>met z (D.a⁻¹ • H.T z)) ck
  exact kn_actual_each_genuine_centered_Killing_one_form_jet_is_the_full_nonlinear_covariant_jet_on_every_physical_chart_target_and_is_smooth_there C ξ overlap cv sym
    (fun q=>(kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone H D σo σ os sec n un la C q θ ss (ec q) (ei q) (orient q)).2.2)
    (fun q=>(kn_actual_the_original_dirac_zero_at_its_own_orbit_event_alone_forces_the_true_full_horizontal_second_form_to_vanish_before_model_development_and_makes_the_first_jet_of_the_original_intrinsic_stationary_shift_skew_at_this_same_point H D σ sec C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q) (source q) (zero q) ss (ei q) (fun z _=>cm q z) (pos q)).2.1)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen
