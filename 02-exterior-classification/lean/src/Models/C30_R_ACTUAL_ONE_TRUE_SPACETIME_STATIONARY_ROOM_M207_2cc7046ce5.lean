import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_INPUT_AND_ONE_SMOOTH_TRUE_SECTION_TRANSPORT_BOTH_GLOBAL_TRANSFORMED_MAXWELL_FORMS_AND_ANY_FIRST_FIELD_HCB28516528_M158
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_INPUT_MAKES_ITS_OWN_ADM_ERNST_SMOOTH_EVERYWHERE_AND_ITS_TRUE_RADIAL_POTENTIAL_SMOOTH_WHEREVER_THE_ACTUAL_PHYSICAL_RADIAL_VALUE_IS_POSITIVE_M79
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_STATIONARY_GENERATOR_IN_ITS_ACTUAL_MANIFOLD_CHART_IS_SMOOTH_OF_ALL_ORDERS_AT_EVERY_TRUE_CHART_TARGET_EVENT

/-! The primitive in C30R is ONE covector on the actual DOC; the canonical
gauges of the individual stationary rooms are its four reads. In particular
the original spacetime potential need not be smooth through an interior
black-hole filling, nor is any constant synchronized across different ends. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry StationaryRotation
  StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualGenuineCanonicalPrimitiveOnTheOriginalDOC
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):ActualCovector M:=fun p=>
  knActualOriginalSectionPrimitiveCLM (H.g p) (D.a⁻¹ • H.T p)
    (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p)
    (Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D p)/2) (Real.pi/2)))

theorem kn_actual_the_one_global_canonical_primitive_constructed_from_the_two_true_sections_is_smooth_on_the_entire_original_DOC_in_its_own_physical_charts_including_at_null_original_Killing_events
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    ∀(p:M)(x:E),x∈(extChartAt STModel p).target → (extChartAt STModel p).symm x∈H.outside →
    ContDiffAt ℝ ∞ (actualCovectorChart (knActualGenuineCanonicalPrimitiveOnTheOriginalDOC H D σ) p) x:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ss p x hx hd
  let e:=extChartAt STModel p
  let α:=D.a⁻¹
  let W:=knActualGenuineCanonicalPrimitiveOnTheOriginalDOC H D σ
  let clk:=actualRecoveryOriginalSectionClock H D σ
  let dt:=fderiv ℝ (clk∘e.symm)
  let V:=fun z:E=>α • writtenGenerator H.flow p z
  let g:=chartB (coordTensor H.g p)
  let Q:=fun z:E=>1+g z (V z) (V z)
  let U:=fun z:E=>(1-knActualRawPhysicalMarkedErnst H D (e.symm z))/2
  let d:=fun z:E=>Complex.normSq (U z)
  let R:=fun z:E=>-(d z/Q z) • g z (V z)+(1-d z/Q z) • dt z
  have oe:IsOpen e.target:=isOpen_extChartAt_target p
  have oe':IsOpen (e.target∩e.symm ⁻¹' H.outside):=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage oe H.actualOutside_isOpen
  have cs(z:E)(hz:z∈e.target):ContMDiffAt NativeSpaceTimeModel STModel ∞ e.symm z:=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (oe.mem_nhds hz)
  have cl(z:E)(h:e.symm z∈H.outside):ContMDiffAt STModel RModel ∞ clk (e.symm z):=
    kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss ⟨e.symm z,h⟩
  have lc:ContDiffAt ℝ ∞ (clk∘e.symm) x:=contMDiffAt_iff_contDiffAt.mp ((cl x hd).comp x (cs x hx))
  have vc:ContDiffAt ℝ ∞ V x:=by
    have ca:ContDiffAt ℝ ∞ (fun _:E=>α) x:=contDiffAt_const
    exact ca.smul (H.the_original_physical_Killing_vector_written_in_one_genuine_chart_is_smooth_of_all_orders_on_the_whole_chart_target p x hx)
  have co(i j:Ix4):ContDiffAt ℝ ∞ (fun z=>coordTensor H.g p z i j) x:=
    (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p i j).contDiffAt (oe.mem_nhds hx)
  have vj(i:Ix4):ContDiffAt ℝ ∞ (fun z=>V z i) x:=(axisRead i).contDiff.contDiffAt.comp x vc
  have gv:ContDiffAt ℝ ∞ (fun z=>g z (V z)) x:=by
    let A:=fun z:E=>∑i:Ix4,∑j:Ix4,(coordTensor H.g p z i j * V z i) • axisRead j
    have ident:(fun z=>g z (V z))=A:=by
      funext z
      ext v
      change chartB (coordTensor H.g p) z (V z) v = _
      rw [chartB_eval]
      change (∑i:Ix4,∑j:Ix4,coordTensor H.g p z i j * (V z i * v j))=
        (∑i:Ix4,∑j:Ix4,(coordTensor H.g p z i j * V z i) • axisRead j) v
      simp only [sum_apply,smul_apply,smul_eq_mul,mul_assoc]; rfl
    rw [ident]
    exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>((co i j).mul (vj i)).smul contDiffAt_const))
  have forward(z:E)(hz:z∈e.target):mfderiv NativeSpaceTimeModel STModel e.symm z (V z)=α • H.T (e.symm z):=by
    let J:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel e.symm z
    have h:J (writtenGenerator H.flow p z)=H.T (e.symm z):=by
      have h' := congrArg (fun w:E=>J w) (writtenGenerator_eq_actual H p z hz)
      exact h'.trans (physicalTangent_chart_right_inverse p z hz _)
    change J (α • writtenGenerator H.flow p z)=α • H.T (e.symm z)
    exact (J.map_smul α _).trans (congrArg (fun v:E=>α • v) h)
  have norm(z:E)(hz:z∈e.target):Q z=1+H.g (e.symm z) (α • H.T (e.symm z)) (α • H.T (e.symm z)):=by
    change 1+chartB (coordTensor H.g p) z (V z) (V z)=_
    rw [chartB_physical,forward z hz]
  have safe:Q x≠0:=by
    rw [norm x hx]
    have a:H.g (e.symm x) (α • H.T (e.symm x)) (α • H.T (e.symm x))=α^2*H.g (e.symm x) (H.T (e.symm x)) (H.T (e.symm x)):=by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul];ring
    rw [a]
    exact ne_of_gt (by simpa only [α,sub_neg_eq_add] using (kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la _ hd).1)
  have er:=kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input H D
  have ec:ContDiffAt ℝ ∞ (knActualRawPhysicalMarkedErnst H D∘e.symm) x:=contMDiffAt_iff_contDiffAt.mp ((er.contMDiffAt (H.actualOutside_isOpen.mem_nhds hd)).comp x (cs x hx))
  have uc:ContDiffAt ℝ ∞ U x:=(contDiffAt_const.sub ec).div_const 2
  have dc:ContDiffAt ℝ ∞ d x:=by
    have re:=Complex.reCLM.contDiff.contDiffAt.comp x uc
    have im:=Complex.imCLM.contDiff.contDiffAt.comp x uc
    simp only [d,Complex.normSq_apply]
    exact (re.mul re).add (im.mul im)
  have ratio:ContDiffAt ℝ ∞ (fun z:E=>d z/Q z) x:=dc.div (contDiffAt_const.add (gv.clm_apply vc)) safe
  have rc:ContDiffAt ℝ ∞ R x:=(ratio.neg.smul gv).add ((contDiffAt_const.sub ratio).smul (lc.fderiv_right (by simp)))
  have same:actualCovectorChart W p=ᶠ[𝓝 x] R:=by
    filter_upwards [oe'.mem_nhds (show x∈e.target∩e.symm ⁻¹' H.outside from ⟨hx,hd⟩)] with z hz
    have deriv:dt z=(mfderiv STModel RModel clk (e.symm z)).comp (mfderiv NativeSpaceTimeModel STModel e.symm z):=by
      change fderiv ℝ (clk∘e.symm) z=_
      rw [←mfderiv_eq_fderiv]
      exact mfderiv_comp z ((cl z hz.2).mdifferentiableAt (by simp)) ((cs z hz.1).mdifferentiableAt (by simp))
    let Gx:E→L[ℝ](E→L[ℝ]ℝ):=H.g (e.symm z)
    let X:E:=α • H.T (e.symm z)
    let J:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel e.symm z
    let k:E→L[ℝ]ℝ:=mfderiv STModel RModel clk (e.symm z)
    have nn:Q z=1+Gx X X:=norm z hz.1
    have gm(v:E):chartB (coordTensor H.g p) z (V z) v=Gx X (J v):=by
      have h:=chartB_physical H.g p z (V z) v
      exact h.trans (congrArg (fun w:E=>Gx w (J v)) (forward z hz.1))
    have kd(v:E):dt z v=k (J v):=congrArg (fun L:E→L[ℝ]ℝ=>L v) deriv
    ext v
    change -(Complex.normSq (chiAngle (U z) (Real.pi/2))/(1+Gx X X))*Gx X (J v)+
      (1-Complex.normSq (chiAngle (U z) (Real.pi/2))/(1+Gx X X))*k (J v)=
      -(d z/Q z)*chartB (coordTensor H.g p) z (V z) v+(1-d z/Q z)*dt z v
    rw [kn_sZero_actual_angle_uses_U,nn,gm,kd]
  exact rc.congr_of_eventuallyEq same

theorem kn_actual_every_original_canonical_stationary_room_reads_the_very_same_global_physical_one_form_in_all_four_columns_of_its_own_true_section_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e D.a⁻¹ z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g δ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → 1+g y 0 0≠0 →
      ∀i:Ix4,knActualGenuineCanonicalPrimitiveOnTheOriginalDOC H D σ (s y) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))=w y i:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro s g U δ w ss ei target safe i
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let T:E:=D.a⁻¹ • H.T (s y)
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  obtain ⟨sc,_,ac⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei target
  have time:L (eAxis 0)=T:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have clk:dt (L (eAxis i))=stationTime i:=by
    change mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))=_
    rw [ac];fin_cases i <;> rfl
  change -(δ y/(1+H.g (s y) T T))*H.g (s y) T (L (eAxis i))+(1-δ y/(1+H.g (s y) T T))*dt (L (eAxis i))=w y i
  have eqw:w y=knActualPrimitiveOfSameSectionClock (g y) (δ y) stationTime:=kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock g δ y safe
  rw [eqw,clk,←time]
  rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_global_canonical_primitive_constructed_from_the_two_true_sections_is_smooth_on_the_entire_original_DOC_in_its_own_physical_charts_including_at_null_original_Killing_events
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_canonical_stationary_room_reads_the_very_same_global_physical_one_form_in_all_four_columns_of_its_own_true_section_chart
