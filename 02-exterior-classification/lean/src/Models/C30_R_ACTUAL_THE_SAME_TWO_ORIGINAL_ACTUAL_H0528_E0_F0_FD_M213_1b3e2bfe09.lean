import TOD2_C30R_ACTUAL_FROM_THE_TRUE_TWO_GAUSS_SLOTS_AND_SAME_ADM_CHARGES_THE_ORIGINAL_METRIC_AND_DYONIC_FARADAY_ARE_RECOVERED_BY_ONE_INTRINSIC_INVE_H998F341AA9_M176
import integration_tod3.RecoveryActualPredevelopmentInversePhaseIsTheOriginalPhysicalMaxwellTensor
import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_INPUT_AND_ONE_SMOOTH_TRUE_SECTION_TRANSPORT_BOTH_GLOBAL_TRANSFORMED_MAXWELL_FORMS_AND_ANY_FIRST_FIELD_HCB28516528_M158
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_INPUT_MAKES_ITS_OWN_ADM_ERNST_SMOOTH_EVERYWHERE_AND_ITS_TRUE_RADIAL_POTENTIAL_SMOOTH_WHEREVER_THE_ACTUAL_PHYSICAL_RADIAL_VALUE_IS_POSITIVE_M79
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "E" => SpaceTimeModel

theorem kn_actual_at_a_single_original_source_event_its_one_true_zero_magnetic_measurement_and_its_stationary_second_potential_force_every_real_column_to_be_the_negative_clock_exterior_radial_differential
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (y:E) (hy:y∈Ω) (safe:0<1+g y 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let V:=knActualOriginalReducedSecondPotential Er
    let B:=registeredAngleSecond U K w t
    let p:=fun z:E=> -(V z).re
    ∀J:FourMatrix,ηLorentzFour=J.transpose*G y*J → 0<J.det → (∀i:Ix3,J 0 i.succ=0) →
      actualPairMagneticWritten G (readRealTwo B) y J 1=0 →
      ∀i j:Ix4,readRealTwo B y i j=
        (eAxis j 0)*fderiv ℝ p y (eAxis i)-(eAxis i 0)*fderiv ℝ p y (eAxis j):=by
  intro U t w G V B p J ortho plus horizontal mag
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P y hy safe
  obtain ⟨lor,_,sk,_,_⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F K P y hy un
  have anti(i j:Ix4):readRealTwo B y i j= -readRealTwo B y j i:=by simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (sk i j)
  have prime:0<1*J.det:=by simpa only [one_mul] using plus
  have jdet:J.det=J 0 0*(actualRecoveryNativeSpatialFrameBlock J).det:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [horizontal,actualRecoveryNativeSpatialFrameBlock,Fin.succAbove_zero]
  have jn:J 0 0≠0:=by intro z;rw [jdet,z,zero_mul] at plus;exact (lt_irrefl 0) plus
  have star0(i:Ix3):(J.transpose*physicalPointDual (G y) (readRealTwo B y) 1*J) 0 i.succ=0:=by
    have h:=congrFun mag i
    exact neg_eq_zero.mp h
  have sp(i j:Ix3):readRealTwo B y i.succ j.succ=0:=by
    have k:=actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric (G y) (readRealTwo B y) J 1 (J 0 0)⁻¹ (Or.inl rfl) lor prime ortho anti (inv_ne_zero jn) (inv_inv _).symm horizontal star0 (frameUnit i.succ) (frameUnit j.succ)
    simpa only [frameTwoEval_axes,show frameUnit i.succ 0=(0:ℝ) by simp [frameUnit,Fin.succ_ne_zero],
      show frameUnit j.succ 0=(0:ℝ) by simp [frameUnit,Fin.succ_ne_zero],zero_mul,sub_zero,mul_zero] using k
  have full:=(kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin Ω g Er Φ F K P y hy un).2
  have form:V=(fun z=>manuscriptV₂ Er (sinAngle t) z/U z):=by
    funext z;change _/chiAngle (U z) (Real.pi/2)=_;rw [kn_sZero_actual_angle_uses_U]
  have time:iTwo (realToComplexSlot stationTime) (B y)=chartPotentialOne V y:=by rw [form];exact full
  have ud:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have vd:DifferentiableAt ℝ V y:=by
    have eq:V=(fun z=> -(1-U z)/U z):=by
      funext z
      change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
      rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    rw [eq]
    have k:DifferentiableAt ℂ (fun a:ℂ=> -(1-a)/a) (U y):=by fun_prop (disch := assumption)
    exact (k.restrictScalars ℝ).comp y ud
  have dj:HasFDerivAt p (-(Complex.reCLM.comp (fderiv ℝ V y))) y:=(Complex.reCLM.hasFDerivAt.comp y vd.hasFDerivAt).neg
  have et(i:Ix4):readRealTwo B y 0 i= -(fderiv ℝ p y (eAxis i)):=by
    have a:=congrFun time i
    change iTwo (realToComplexSlot stationTime) (B y) i=fderiv ℝ V y (eAxis i) at a
    rw [show iTwo (realToComplexSlot stationTime) (B y) i=B y 0 i by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]] at a
    rw [dj.fderiv]
    change (B y 0 i).re= -(-((fderiv ℝ V y (eAxis i)).re))
    rw [neg_neg]
    exact congrArg Complex.re a
  intro i j
  refine Fin.cases ?_ (fun u=>?_) i
  · refine Fin.cases ?_ (fun v=>?_) j
    · have h:=anti 0 0
      rw [sub_self];linarith only [h]
    · simpa [eAxis,Pi.single_apply,Fin.succ_ne_zero,(Fin.succ_ne_zero v).symm] using et v.succ
  · refine Fin.cases ?_ (fun v=>?_) j
    · rw [anti,et,neg_neg]
      simp [eAxis,Pi.single_apply,Fin.succ_ne_zero,(Fin.succ_ne_zero u).symm]
    · simpa [eAxis,Pi.single_apply,Fin.succ_ne_zero,(Fin.succ_ne_zero u).symm,(Fin.succ_ne_zero v).symm] using sp u v

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (x:M) (hx:x∈H.outside) (nz:((1-knActualRawPhysicalMarkedErnst H D x)/2:ℂ)≠0):
    MDifferentiableAt STModel RModel (fun z=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re) x:=by
  let E₀:=knActualRawPhysicalMarkedErnst H D
  let u:ℂ→ℂ:=fun b=>(1-b)/2
  have re(z:ℂ):knActualReducedErnstValueAt z= -(1-u z)/u z:=by
    change -(sinAngle (Real.pi/2))*(1-u z)/chiAngle (u z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have us:ContDiffAt ℝ ∞ u (E₀ x):=by dsimp only [u];fun_prop
  have rr:ContDiffAt ℝ ∞ (fun z=> -(knActualReducedErnstValueAt z).re) (E₀ x):=by
    have v:ContDiffAt ℝ ∞ (fun z=> -(1-u z)/u z) (E₀ x):=by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.sub us).neg.mul (kn_actual_smooth_inverse_of_a_complex_scalar_on_a_real_normed_space u (E₀ x) ∞ us nz)
    have c:ContDiffAt ℝ ∞ (fun z=>knActualReducedErnstValueAt z) (E₀ x):=v.congr_of_eventuallyEq (Eventually.of_forall re)
    exact (Complex.reCLM.contDiff.contDiffAt.comp _ c).neg
  have ec:ContMDiffAt STModel 𝓘(ℝ,ℂ) ∞ E₀ x:=(kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input H D).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)
  exact ((contMDiffAt_iff_contDiffAt.mpr rr).comp x ec).mdifferentiableAt (by simp)

def knActualOriginalScalarDifferentialRead (f:M→ℝ) (x:M) (v:TVec x):ℝ:=
  (show TVec x→L[ℝ]ℝ from mfderiv STModel RModel f x) v

def knActualOriginalSecondNegativeClockRadialWedge
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):M→ChartBilinear:=fun x=>
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let dp:E→L[ℝ]ℝ:=mfderiv STModel RModel (fun z=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re) x
  dp.smulRight dt-dt.smulRight dp

theorem kn_actual_the_single_true_zero_magnetic_row_in_the_actual_Hodge_oriented_source_at_an_orbit_forces_the_actual_second_global_Maxwell_tensor_on_that_entire_physical_tangent_space_to_be_the_negative_real_clock_wedge_dp
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (b₀:ℝ)
    (source:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K₀ Ef X db b₀)
    (zero:S₀.magnetic=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (knActualGlobalOriginalHorizontalSecondFieldAt H D σ (σ q).val).1=
      knActualOriginalSecondNegativeClockRadialWedge H D σ (σ q).val:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e ss ec ei
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let a:=fun x:M=>α*D.electric x
  let b:=fun x:M=>α*D.magnetic x
  let k: M:=(σ q).val
  let pt:H'.outside:=⟨k,reg.symm ▸ (σ q).property⟩
  let y:=restTimeWrittenSlice 0 (e q)
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  obtain ⟨same,ds,onto⟩:=kn_actual_every_true_orbit_chart_of_a_genuine_horizontal_section_has_the_original_physical_center_and_a_surjective_four_dimensional_tangent_at_its_literal_zero_clock H D σ sec C q ss ec ei
  change s y=k at same
  obtain ⟨P,pq,pr,py,rot,safe,_,rows⟩:=source
  have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q P pq pr
  have sr:(fun z:E=>(P.read z).val)=s:=funext pr
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  have gy:P.metric y=g y:=by
    simpa only [sr] using (kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ pt P proper).1 y py
  let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor s T (actualOrientedDual D.orientation H.g T)
  let K:=P.originalCorrected a b
  let Q:=actualRecoveryNativeOriginalComplexTensor s (knActualPhysicalCorrectedRealTwo H' o a b) (actualCorrectedTwistTwo H' o a b)
  have Ky:K y=Q y:=by
    simpa only [sr] using kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o proper a b y py
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi a b z
  let p:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  let dp:E→L[ℝ]ℝ:=mfderiv STModel RModel p (s y)
  have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator P.dom P.metric Er Φ F K rot y py (safe y py)
  have dom:s y∈H.outside:=by rw [same];exact (σ q).property
  have dP:MDifferentiableAt STModel RModel p (s y):=
    kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator H D (s y) dom un
  have proj:restActualGraphProjection y∈e.target:=by
    change restActualGraphProjection (restTimeWrittenSlice 0 (e q))∈e.target
    rw [rest_actual_graph_projection_slice];exact e.map_source (C.memSource q)
  have dj(w:E):dt (L w)=w 0:=(kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei proj).2.2 w
  have chain:mfderiv NativeSpaceTimeModel RModel (p∘s) y=dp.comp L:=mfderiv_comp y dP (ds.mdifferentiableAt (by simp))
  have jet(w:E):fderiv ℝ (p∘s) y w=dp (L w):=by
    rw [mfderiv_eq_fderiv] at chain
    exact congrArg (fun h:E→L[ℝ]ℝ=>h w) chain
  have good:1+g y 0 0≠0:=by rw [←gy];exact (safe y py).ne'
  let B:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
  let Ω:=knActualOriginalSecondNegativeClockRadialWedge H D σ
  have eq:=kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section H D σ e y ss ei proj good un
  obtain ⟨jp,ortho,horiz,_,_,_,_,_,_,_,_,m₂,_⟩:=rows
  have pts:=kn_actual_at_a_single_original_source_event_its_one_true_zero_magnetic_measurement_and_its_stationary_second_potential_force_every_real_column_to_be_the_negative_clock_exterior_radial_differential P.dom P.metric Er Φ F K rot y py (safe y py) _ ortho jp horiz (m₂.symm.trans zero)
  have hdiff:actualRecoveryNativeOriginalComplexTensor s (fun z=>(B z).1-Ω z) (fun _=>0) y=0:=by
    funext i j
    apply Complex.ext
    · change (B (s y)).1 (L (eAxis i)) (L (eAxis j))-
          (dp (L (eAxis i))*dt (L (eAxis j))-dt (L (eAxis i))*dp (L (eAxis j)))=0
      have first:=congrArg Complex.re (congrFun (congrFun eq i) j)
      have native:(B (s y)).1 (L (eAxis i)) (L (eAxis j))=(registeredAngleSecond U K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))) (Real.pi/2) y i j).re:=by
        let δ:=registeredAngleD U (Real.pi/2)
        have gw:actualRecoveryNativeGaugeFromOldMetric P.metric δ y=actualRecoveryNativeGaugeFromOldMetric g δ y:=by
          unfold actualRecoveryNativeGaugeFromOldMetric
          rw [gy]
        have regEq:registeredAngleSecond U K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2) y=
            registeredAngleSecond U Q (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2) y:=by
          simp only [registeredAngleSecond,rankScaledField,rankUnscaledField,gw,Ky]
        have val:(B (s y)).1 (L (eAxis i)) (L (eAxis j))=(registeredAngleSecond U Q (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2) y i j).re:=first
        exact val.trans (congrArg (fun r:Two=>(r i j).re) regEq.symm)
      have value:(B (s y)).1 (L (eAxis i)) (L (eAxis j))=
          (eAxis j 0)*fderiv ℝ (p∘s) y (eAxis i)-(eAxis i 0)*fderiv ℝ (p∘s) y (eAxis j):=native.trans (pts i j)
      rw [value,jet,jet,dj,dj]
      ring
    · rfl
  have vanish:=(kn_actual_a_single_full_rank_native_spacetime_read_of_the_complex_physical_first_field_as_zero_annihilates_its_entire_two_real_tensors_on_all_original_tangents_and_therefore_in_every_other_chart_through_the_same_event s (fun z=>(B z).1-Ω z) (fun _=>0) y onto hdiff).1
  change (B (s y)).1-Ω (s y)=0 at vanish
  rw [same] at vanish
  exact sub_eq_zero.mp vanish

theorem kn_actual_the_one_chosen_zero_Dirac_electric_magnetic_and_second_magnetic_readings_on_each_original_orbit_give_the_two_true_electromagnetic_fields_F1_zero_and_F2_the_negative_clock_wedge_the_radial_potential_throughout_the_entire_DOC_without_a_zero_shift_or_any_independent_tetrad
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let clk:=actualRecoveryOriginalSectionClock H D σ
    let p:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let F₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let F₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀x∈H.outside,(F₁ x).1=0 ∧ (F₁ x).2=0 ∧
      (∀u v:TVec x,(F₂ x).1 u v=
        (knActualOriginalScalarDifferentialRead p x u)*(knActualOriginalScalarDifferentialRead clk x v)-
        (knActualOriginalScalarDifferentialRead clk x u)*(knActualOriginalScalarDifferentialRead p x v)) ∧
      (∀v:TVec x,(F₂ x).1 (D.a⁻¹ • H.T x) v= -(knActualOriginalScalarDifferentialRead p x v)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro clk p F₁ F₂ ss ce ci
  let Ω:=knActualOriginalSecondNegativeClockRadialWedge H D σ
  have z₁:=(kn_actual_zero_first_electric_and_magnetic_measurements_in_the_single_genuine_oriented_Dirac_room_over_each_original_orbit_force_the_entire_global_complex_first_field_to_vanish_on_all_original_DOC_events_even_where_the_stationary_Killing_field_is_null H D σ sec C orient θ slots K E₁ X db b₀ source (fun q=>⟨(zero q).1,(zero q).2.1⟩) ss ce ci).1
  have dP(x:M)(hx:x∈H.outside):MDifferentiableAt STModel RModel p x:=by
    have g:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx
    apply kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator H D x hx
    intro nz
    have pos:0<((1-knActualRawPhysicalMarkedErnst H D x)/2:ℂ).re:=g.2.1
    rw [nz] at pos
    exact (lt_irrefl 0) pos
  have scalar(t:ℝ)(x:M)(hx:x∈H.outside):p (H.flow.eval t x)=p x:=
    congrArg (fun z:ℂ=> -(knActualReducedErnstValueAt z).re) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D x hx t)
  have der(t:ℝ)(x:M)(hx:x∈H.outside)(v:TVec x):
      knActualOriginalScalarDifferentialRead p (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x v)=knActualOriginalScalarDifferentialRead p x v:=by
    let φ:=H.flow.eval t
    have hy:φ x∈H.outside:=H.outside_stationary t hx
    have germ:p∘φ=ᶠ[𝓝 x]p:=by filter_upwards [H.actualOutside_isOpen.mem_nhds hx] with a ha;exact scalar t a ha
    have j:=germ.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp x (dP _ hy) ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))] at j
    exact congrArg (fun L:TVec x→L[ℝ]ℝ=>L v) j
  have stat:KnActualOriginalDOCPhysicalTensorInvariant H Ω:=by
    intro t x hx u v
    let φ:=H.flow.eval t
    let J:=mfderiv STModel STModel φ x
    have d:=kn_actual_for_every_true_stationary_time_translation_of_the_original_DOC_the_covector_of_the_normalized_clock_of_the_same_section_pulls_back_to_itself_on_every_physical_tangent H D σ ⟨x,hx⟩ t ss
    have dc(w:TVec x):knActualOriginalScalarDifferentialRead clk (φ x) (J w)=knActualOriginalScalarDifferentialRead clk x w:=d w
    change (knActualOriginalScalarDifferentialRead p (φ x) (J u))*(knActualOriginalScalarDifferentialRead clk (φ x) (J v))-(knActualOriginalScalarDifferentialRead clk (φ x) (J u))*(knActualOriginalScalarDifferentialRead p (φ x) (J v))=
      (knActualOriginalScalarDifferentialRead p x u)*(knActualOriginalScalarDifferentialRead clk x v)-(knActualOriginalScalarDifferentialRead clk x u)*(knActualOriginalScalarDifferentialRead p x v)
    rw [der t x hx u,der t x hx v,dc u,dc v]
  have i₂:=(kn_actual_the_real_section_clock_and_the_original_four_physical_source_forms_force_both_global_projectively_rotated_Maxwell_fields_to_be_stationary_in_their_two_real_parts_on_the_entire_original_DOC H D σ θ ss).2.1
  have diff:KnActualOriginalDOCPhysicalTensorInvariant H (fun x=>(F₂ x).1-Ω x):=by
    intro t x hx u v
    exact congrArg₂ (fun a b:ℝ=>a-b) (i₂ t x hx u v) (stat t x hx u v)
  have src(q:OrbitSpace H.flow H.outside):(F₂ (σ q).val).1-Ω (σ q).val=0:=sub_eq_zero.mpr
    (kn_actual_the_single_true_zero_magnetic_row_in_the_actual_Hodge_oriented_source_at_an_orbit_forces_the_actual_second_global_Maxwell_tensor_on_that_entire_physical_tangent_space_to_be_the_negative_real_clock_wedge_dp H D σ sec C orient θ q (slots q) (K q) (E₁ q) (X q) (db q) (b₀ q) (source q) (zero q).2.2 ss (ce q) (ci q))
  have all:=kn_actual_any_invariant_physical_tensor_on_the_original_DOC_vanishing_on_a_single_section_of_its_genuine_orbit_quotient_vanishes_everywhere_without_any_stationary_norm_or_nonnull_assumption H D σ sec (fun z=>(F₂ z).1-Ω z) diff src
  intro x hx
  have form:(F₂ x).1=Ω x:=sub_eq_zero.mp (all x hx)
  refine ⟨(z₁ x hx).1,(z₁ x hx).2,?_,?_⟩
  · intro u v;rw [form];rfl
  · intro v
    let γ:=fun t:ℝ=>H.flow.eval t x
    have time:knActualOriginalScalarDifferentialRead clk x (D.a⁻¹ • H.T x)=1:=
      actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss ⟨x,hx⟩
    have zdir:knActualOriginalScalarDifferentialRead p x (D.a⁻¹ • H.T x)=0:=by
      have st: (fun t:ℝ=>p (H.flow.eval t x))=(fun _=>p x):=funext (fun t=>scalar t x hx)
      have c0:γ 0=x:=H.flow.zero x
      have dγ:MDifferentiableAt RModel STModel γ 0:=(H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
      have ds:MDifferentiableAt STModel RModel p (γ 0):=c0.symm ▸ dP x hx
      let j:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel p x
      have h:fderiv ℝ (p∘γ) 0 1=j (H.T x):=by
        rw [←mfderiv_eq_fderiv,mfderiv_comp 0 ds dγ]
        change mfderiv STModel RModel p (γ 0) (velocity γ 0)=_
        rw [(H.complete_generator x).2 0,c0,H.flow.zero]
        rfl
      have const:p∘γ=(fun _:ℝ=>p x):=st
      rw [const] at h
      have hc:HasFDerivAt (fun _:ℝ=>p x) (0:ℝ→L[ℝ]ℝ) 0:=hasFDerivAt_const _ _
      have ht:j (H.T x)=0:=by simpa only [hc.fderiv,_root_.zero_apply] using h.symm
      change j (D.a⁻¹ • H.T x)=0
      rw [j.map_smul,ht,smul_zero]
    rw [form]
    change (knActualOriginalScalarDifferentialRead p x (D.a⁻¹ • H.T x))*(knActualOriginalScalarDifferentialRead clk x v)-
      (knActualOriginalScalarDifferentialRead clk x (D.a⁻¹ • H.T x))*(knActualOriginalScalarDifferentialRead p x v)=_
    rw [zdir,time,zero_mul,one_mul,zero_sub]

theorem kn_actual_the_inverse_of_the_true_ADM_duality_angle_recovers_the_original_Maxwell_field_and_its_same_oriented_Hodge_on_all_physical_tangents_at_every_original_DOC_event
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (θ:ℝ) (x:M) (hx:x∈H.outside):
    let W:=actualOrientedDual o H.g H.F
    let E₀:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
    let B:=actualOrientedDual o H.g E₀
    ∀u v:TVec x,knActualIntrinsicComplexPairRead (H.F x,W x) u v=
      (Complex.mk (Real.cos θ) (-Real.sin θ))*knActualIntrinsicComplexPairRead (E₀ x,B x) u v:=by
  intro W E₀ B
  let G:=actualRecoveryUnrotateTensor H.F W (Real.sin θ) (Real.cos θ)
  let e:=extChartAt STModel x
  let z:=e x
  have xs:x∈e.source:=mem_extChartAt_source x
  have zz:z∈e.target:=e.map_source xs
  have back:e.symm z=x:=e.left_inv xs
  have hd:e.symm z∈H.outside:=back.symm ▸ hx
  let g:=coordTensor H.g x z
  let f:=coordTensor H.F x z
  let w:=coordTensor W x z
  let a:=o.sign x z
  have wr(i j:Ix4):w i j=physicalPointDual g f a i j:=by
    rw [physicalPointDual_eq_coord (coordTensor H.g x) (coordTensor H.F x) z]
    exact actualOrientedDual_chart_receipt o H.g H.F H.lorentz x z zz hd i j
  have rr(i j:Ix4):physicalPointDual g w a i j= -f i j:=by
    rw [physicalPointDual_eq_coord (coordTensor H.g x) (coordTensor W x) z]
    exact (actualOrientedDual_chart_receipt o H.g W H.lorentz x z zz hd i j).symm.trans (actualOrientedDual_twice_chart o H.g H.F H.lorentz H.F_alt x z zz hd i j)
  have ew:coordTensor E₀ x z=Real.cos θ • f+(-Real.sin θ) • w:=by ext i j;rfl
  have mat:coordTensor B x z=coordTensor G x z:=by
    ext i j
    have h:=actualOrientedDual_chart_receipt o H.g E₀ H.lorentz x z zz hd i j
    rw [←physicalPointDual_eq_coord] at h
    change coordTensor B x z i j=physicalPointDual g (coordTensor E₀ x z) a i j at h
    rw [h,ew,actual_recovery_signed_native_Hodge_is_linear_in_both_original_fields,←wr,rr]
    change Real.cos θ*w i j+(-Real.sin θ)*(-f i j)=Real.sin θ*f i j+Real.cos θ*w i j
    ring
  have ch:chartB (coordTensor B x) z=chartB (coordTensor G x) z:=by
    simp only [chartB,mat]
  let J:TVec x→L[ℝ]E:=mfderiv STModel NativeSpaceTimeModel e x
  have same(R:MetricField M)(u v:TVec x):chartB (coordTensor R x) z (J u) (J v)=R x u v:=by
    refine (chartB_physical R x z (J u) (J v)).trans ?_
    have rev(a:TVec x):mfderiv NativeSpaceTimeModel STModel e.symm z (J a)=a:=
      physicalTangent_chart_right_inverse_at_source x x xs a
    change R (e.symm z) (mfderiv NativeSpaceTimeModel STModel e.symm z (J u)) (mfderiv NativeSpaceTimeModel STModel e.symm z (J v))=R x u v
    rw [rev u,rev v,back]
  intro u v
  have h:B x u v=G x u v:=(same B u v).symm.trans ((congrArg (fun w:ChartBilinear=>w (J u) (J v)) ch).trans (same G u v))
  have j:=Real.sin_sq_add_cos_sq θ
  apply Complex.ext
  · rw [Complex.mul_re]
    change H.F x u v=Real.cos θ*E₀ x u v-(-Real.sin θ)*B x u v
    rw [h]
    change H.F x u v=Real.cos θ*(Real.cos θ*H.F x u v+(-Real.sin θ)*W x u v)-(-Real.sin θ)*(Real.sin θ*H.F x u v+Real.cos θ*W x u v)
    linear_combination -(H.F x u v)*j
  · rw [Complex.mul_im]
    change W x u v=Real.cos θ*B x u v+(-Real.sin θ)*E₀ x u v
    rw [h]
    change W x u v=Real.cos θ*(Real.sin θ*H.F x u v+Real.cos θ*W x u v)+(-Real.sin θ)*(Real.cos θ*H.F x u v+(-Real.sin θ)*W x u v)
    linear_combination -(W x u v)*j

theorem kn_actual_the_same_signed_original_ADM_fluxes_and_one_reduced_Gauss_mark_per_physical_orbit_give_the_full_original_metric_and_both_unphased_Maxwell_parts_together_with_the_genuine_negative_second_field_and_vacuum_on_the_actual_DOC
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let Z:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let _B:=actualOrientedDual D.orientation H.g Z
    let HR:=knActualPhysicalCorrectedRealTwo H' o (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let HI:=actualCorrectedTwistTwo H' o (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let F₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let F₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:ℝ:=Real.sqrt (Complex.normSq Q)
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀x∈H.outside,
      let T:=α • H.T x
      let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
      let d:=Complex.normSq (chiAngle U (Real.pi/2))
      let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
      let p:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
      let dp:E→L[ℝ]ℝ:=mfderiv STModel RModel p x
      let w:=knActualOriginalSectionPrimitiveCLM (H.g x) T dt d
      let V:=fun v:TVec x=>v-w v • T
      let orig:ChartBilinear×ChartBilinear:=(H.F x,actualOrientedDual D.orientation H.g H.F x)
      let invPhase:=Complex.mk (Real.cos θ) (-Real.sin θ)
      c*knActualOriginalCoulombPotentialAt H D x=(β:ℂ)*U ∧
      (F₁ x).1=0 ∧ (F₁ x).2=0 ∧
      ∀u v:TVec x,
        (F₂ x).1 u v=dp u*dt v-dt u*dp v ∧ H.g x u v=d⁻¹*g₀ x (V u) (V v) ∧
        knActualIntrinsicComplexPairRead orig u v=
          invPhase*(-(β:ℂ)/2)*knActualIntrinsicComplexPairRead (HR x,HI x) u v ∧
        knActualIntrinsicComplexPairRead orig u v=
          invPhase*((β:ℂ)*(U/star U))*knActualIntrinsicComplexPairRead (F₂ x) (V u) (V v) ∧
        (Qe=0→Qm=0→H.F x u v=0 ∧ actualOrientedDual D.orientation H.g H.F x u v=0):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o c Z B HR HI F₁ F₂ g₀ far Qe Qm Q β phase ss ce ci x hx T U d dt p dp w V orig invPhase
  obtain ⟨_,_,raw,zr,zi,_,_,inv⟩:=
    kn_actual_the_original_global_Einstein_Maxwell_metric_and_dyonic_Faraday_are_the_genuine_intrinsic_inverse_of_the_same_transformed_metric_and_second_field_on_every_physical_tangent_including_at_null_Killing_events_and_zero_charge H τ D mp s sc sp σo σ os sec n un la C orient θ slots K E₁ X db b₀ source (fun q=>⟨(zero q).1,(zero q).2.1⟩) phase ss ce ci x hx
  obtain ⟨_,_,second,_⟩:=
    kn_actual_the_one_chosen_zero_Dirac_electric_magnetic_and_second_magnetic_readings_on_each_original_orbit_give_the_two_true_electromagnetic_fields_F1_zero_and_F2_the_negative_clock_wedge_the_radial_potential_throughout_the_entire_DOC_without_a_zero_shift_or_any_independent_tetrad H D σo σ os sec n un la C orient θ slots K E₁ X db b₀ source zero ss ce ci x hx
  refine ⟨raw,zr,zi,?_⟩
  intro u v
  obtain ⟨metric,komar,field,vac⟩:=inv u v
  have undo:knActualIntrinsicComplexPairRead orig u v=invPhase*knActualIntrinsicComplexPairRead (Z x,B x) u v:=
    kn_actual_the_inverse_of_the_true_ADM_duality_angle_recovers_the_original_Maxwell_field_and_its_same_oriented_Hodge_on_all_physical_tangents_at_every_original_DOC_event H D.orientation θ x hx u v
  refine ⟨second u v,metric,?_,?_,?_⟩
  · rw [undo,komar,mul_assoc]
  · have f:knActualIntrinsicComplexPairRead (Z x,B x) u v=((β:ℂ)*(U/star U))*knActualIntrinsicComplexPairRead (F₂ x) (V u) (V v):=field
    exact undo.trans ((congrArg (fun z:ℂ=>invPhase*z) f).trans (mul_assoc invPhase ((β:ℂ)*(U/star U)) _).symm)
  · intro qe qm
    have bz:β=0:=by
      change Real.sqrt (Complex.normSq (((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)))=0
      rw [qe,qm];simp
    rw [vac bz,mul_zero] at undo
    exact ⟨congrArg Complex.re undo,congrArg Complex.im undo⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_signed_original_ADM_fluxes_and_one_reduced_Gauss_mark_per_physical_orbit_give_the_full_original_metric_and_both_unphased_Maxwell_parts_together_with_the_genuine_negative_second_field_and_vacuum_on_the_actual_DOC
