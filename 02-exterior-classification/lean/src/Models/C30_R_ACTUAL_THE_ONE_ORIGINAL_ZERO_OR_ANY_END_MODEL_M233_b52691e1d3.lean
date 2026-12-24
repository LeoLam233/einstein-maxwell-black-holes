import TOD2_C30R_ACTUAL_EACH_ORIGINAL_ZERO_DIRAC_ORBIT_FORCES_ITS_TRUE_SECTION_SHAPE_TO_VANISH_AND_THE_COVARIANT_JET_OF_ITS_GENUINE_STATIONARY_SHIFT_TO_BE_KILLING_IN_ITS_OWN_PHYSICAL_ORBIT_CHART_M194
import TOD2_C30R_ACTUAL_EVERY_GENUINE_SPACETIME_CELL_IN_THE_ORIGINAL_STATIONARY_SECTION_OWNS_BOTH_FULL_NATIVE_MAXWELL_TENSORS_AND_ITS_UNREDUCED_ERNST_EQUATIONS_BEFORE_ANY_ROUND_ENDPOINT_MODEL_M225
import TOD2_C30R_ACTUAL_THE_TRUE_COMPLEX_SECOND_MAXWELL_LAW_AND_ORIGINAL_KILLING_SHIFT_FORCE_THE_SAME_LOG_TO_BE_HARMONIC_AND_THE_SAME_CARTAN_DIRECTIONAL_SCALAR_TO_HAVE_ZERO_DERIVATIVE_BEFORE_ANY_ROUNDNESS_M201
import TOD2_C30R_ACTUAL_ONE_ORIGINAL_REGISTERED_ZERO_CURVATURE_SLOT_OVER_EACH_ORBIT_PAYS_THE_FULL_PHYSICAL_SPATIAL_TWO_FORM_ON_EVERY_SECTION_CHART_AND_THE_ENTIRE_CANONICAL_PRIMITIVE_IN_EACH_TRUE_STATIONARY_ROOM_M178
import TOD2_FORWARD_KN_ACTUAL_REAL_GAUSS_LAPSE_AND_POTENTIAL_SMOOTH_AT_THEIR_OWN_CENTERS_IN_THE_ORIGINAL_PHYSICAL_ATLAS_ARE_SMOOTH_ON_EVERY_WHOLE_NAT_HC347E8E56C_M113
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_SINGLE_HORIZONTAL_SPIN_MEASUREMENT_AND_THE_POSITIVE_RADIAL_BRANCH_PAY_BOTH_MAXWELL_LAWS_AND_THE_COMPLETE_PHYSICAL_ELECTRIC_WEDGE_IN_THE_SAME_OPEN_ROOM_M91
import TOD2_C30R_ACTUAL_THE_CARTAN_OBSERVABLE_IN_ONE_GENUINE_DIRAC_TETRAD_PER_ORIGINAL_ORBIT_IS_THE_SINGLE_INTRINSIC_SHIFT_CONTRACTION_AND_HAS_ITS_TRUE_READING_THROUGHOUT_EVERY_ORIGINAL_SECTION_CHART_M197
import TOD2_FORWARD_KN_ACTUAL_ONE_GOOD_SPACETIME_ADAPTED_REGISTRATION_PER_ORIGINAL_ORBIT_SUFFICES_FOR_A_SINGLE_AXIAL_CONSTANT_ON_THE_ENTIRE_CONNECTED_EXTERIOR_M61
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117

/-! One true zero Dirac slot per orbit fixes the full physical spatial
curvature globally. On the same positively marked stationary room integrate
the canonical curl in time, obtain the genuinely closed second Maxwell
field, and take its two different Hodge contractions. Thus the original
log potential is harmonic and its Killing derivative constant on the
entire DOC orbit before a parallel Hessian, axial fixed point or polar
development has been supplied. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse SpatialChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 14000000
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

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_original_Dirac_book_and_its_true_primitive_in_an_original_section_chart_per_orbit_force_harmonicity_and_one_constant_Cartan_drift_everywhere_before_any_Hessian_or_end_model
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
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
    (∀q,actualRecoveryDensityLaplace (C.metric q) (u∘(C.chart q).symm) (C.chart q q)=0) ∧
    (∀q,HasFDerivAt (a∘(C.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) (C.chart q q)) ∧
      ∀q q₀,a q=a q₀:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N p u a ss ec ei unit orth np gap cm pos dp smooth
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
  have measurements(q:OrbitSpace H.flow H.outside):actualRecoveryDensityLaplace (C.metric q) (u∘(C.chart q).symm) (C.chart q q)=0 ∧ HasFDerivAt (a∘(C.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) (C.chart q q):=by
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
    obtain ⟨ws,tm,all⟩:=kn_actual_the_genuine_original_stationary_room_transports_its_entire_zero_clock_spatial_primitive_measurement_to_all_times_and_all_sixteen_components_without_a_second_curvature_read B.dom B.metric Er Φ F K orig safe base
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
    have metrics:(C.metric q)=ᶠ[𝓝 x]h:=(op.eventually_mem hx).mono (fun z hz=>(same z hz).1)
    have oldK:=((kn_actual_the_original_dirac_zero_at_its_own_orbit_event_alone_forces_the_true_full_horizontal_second_form_to_vanish_before_model_development_and_makes_the_first_jet_of_the_original_intrinsic_stationary_shift_skew_at_this_same_point H D σ sec C θ q (S₀ q) (K₀ q) (Ef q) (X q) (db q) (b₀ q) (source q) (zero q) ss (ei q) (fun y _=>cm q y) (center q)).2.1)
    have kk:actualRecoveryCovectorJet h r₁ x+(actualRecoveryCovectorJet h r₁ x).transpose=0:=by
      have eq:=same_native_one_form_covariant_jet_from_a_germ metrics ((op.eventually_mem hx).mono (fun z hz=>(same z hz).2))
      rw [←eq];exact oldK
    obtain ⟨harm,_,deriv⟩:=kn_actual_the_closed_second_Maxwell_field_and_the_original_Killing_shift_on_the_true_primitive_force_harmonicity_and_zero_Cartan_drift_differential_before_any_parallelism_or_round_development
      Ω B.metric Er Φ F K src (fun z hz=>(props _ hz).1) 0 d x hp gap' (fun z hz=>(props _ hz).2.1) hx
      (fun i=>(ws i).mono sub) (fun z _=>tm z) (fun z hz=>all z (sub hz)) kk
    refine ⟨(kn_actual_equality_of_two_physical_metric_and_potential_germs_on_one_open_three_room_preserves_the_exact_density_Laplace_value_at_every_point_even_when_the_two_extensions_differ_elsewhere O op (C.metric q) h (u∘e.symm) ℓ (fun z hz=>(same z hz).1) logeq x hx).trans harm,?_⟩
    apply deriv.congr_of_eventuallyEq
    filter_upwards [op.eventually_mem hx] with z hz
    obtain ⟨con,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω B.metric Er Φ F K src (fun z hz=>(props z hz).1) (v z) hz (hp z hz)
    have low:r₁ z=(h z).mulVec (Xr z):=funext (fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node GB (v z) con lor sy (hp z hz) i)
    have symm(i j:Ix3):h z i j=h z j i:=congrArg (fun m:FourMatrix=>m j.succ i.succ) sy
    have raised:actualNativeRaiseCovector (C.metric q) (ξ q) z=Xr z:=by
      change (C.metric q z)⁻¹ *ᵥ (ξ q z)=_
      rw [(same z hz).1,(same z hz).2,low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit (h z) symm (hp z hz)),Matrix.one_mulVec]
    rw [frame q (target z hz)]
    unfold actualRecoveryAxialElectricRead
    rw [gd z hz,raised]
  have derivative:=fun q=>(measurements q).2
  refine ⟨fun q=>(measurements q).1,derivative,?_⟩
  intro q q₀
  exact kn_actual_one_zero_differential_in_any_single_physical_chart_per_original_point_gives_one_constant_on_the_entire_connected_open_side C univ isOpen_univ
    (kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H) a
    (fun z _=>⟨z,C.memSource z,derivative z⟩) q (mem_univ _) q₀ (mem_univ _)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_Dirac_book_and_its_true_primitive_in_an_original_section_chart_per_orbit_force_harmonicity_and_one_constant_Cartan_drift_everywhere_before_any_Hessian_or_end_model
