import TOD2_C30R_ACTUAL_EVERY_GENUINE_SPACETIME_CELL_IN_THE_ORIGINAL_STATIONARY_SECTION_OWNS_BOTH_FULL_NATIVE_MAXWELL_TENSORS_AND_ITS_UNREDUCED_ERNST_EQUATIONS_BEFORE_ANY_ROUND_ENDPOINT_MODEL_M225
import TOD2_C30R_ACTUAL_ONE_TRUE_SPACETIME_COVECTOR_EXPLICITLY_CONSTRUCTED_FROM_THE_TWO_ORIGINAL_SECTIONS_IS_SMOOTH_ON_THE_WHOLE_DOC_AND_IS_THE_GAUGE_ON_EVERY_PHYSICAL_STATIONARY_ROOM_M207
import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213
import TOD2_C30R_ACTUAL_ONE_GENUINE_EUCLIDEAN_DEVELOPMENT_AND_THE_ORIGINAL_EINSTEIN_MAXWELL_CELL_FORCE_THE_FULL_NON_MP_LOGARITHMIC_HESSIAN_WITHOUT_MOVING_A_SPINOR_OR_FRAME_TO_THIS_CHART_M242
import TOD2_C30R_ACTUAL_THE_ONE_ORIGINAL_ZERO_DIRAC_SLOT_PER_ORBIT_AND_ITS_EXPLICIT_PRIMITIVE_PAY_THE_GLOBAL_HARMONIC_LOG_AND_CONSTANT_TRUE_ROTATING_CARTAN_DRIFT_BEFORE_PARALLELISM_OR_ANY_END_MODEL_M233
import TOD2_C30R_ACTUAL_ONE_TRUE_VANISHING_DIRAC_SHAPE_AT_EACH_ORBIT_MAKES_THE_GENUINE_SMOOTH_SHIFT_KILLING_THROUGHOUT_EVERY_FIXED_PHYSICAL_CHART_WITHOUT_AN_OFF_CENTER_FRAME_M224

/-! Read the physical magnetic scalar and its original Killing-law from each oriented electrovac source, with the original two ADM charges fixing its simultaneous quadratic budget. No developed coordinates, roundness, improved spin cover or inner-end hypothesis are used. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse SpatialChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 22000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected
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
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) → (∀q,0<N q) →
    (∀q,0<p q+N q ∧ p q^2-N q^2=d^2) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q z,z∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q z) v) →
    ∀q,let e:=C.chart q
      let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z)) q
      ∃O:Set SpaceModel,IsOpen O ∧ e q∈O ∧ O⊆e.target ∧ ContDiffOn ℝ ∞ (b∘e.symm) O ∧
        ∀z∈O,let J:=actualSpinFrame (C.metric q z)
          J.transpose*actualRecoveryRotationHalfExterior ξ z*J=
            b (e.symm z) • knActualPhysicalSpinFluxMatrix (J.transpose *ᵥ actualRecoveryLogDifferentialAxis (u∘e.symm) z) ∧
          (b (e.symm z))^2+sq3 (J.transpose *ᵥ ξ z)=1-β^2-d^2:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N p u b far Qe Qm charge β phase ss ec ei unit orth np gap cm pos
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  have erased(q:OrbitSpace H.flow H.outside):(S₀ q).E₁=0 ∧ (S₀ q).B₁=0 ∧ (S₀ q).magnetic=0:=by
    obtain ⟨_,k,l,_,m⟩:=actual_zero_defect_fields (S₀ q) (zero q)
    exact ⟨k,l,m⟩
  have cz:=kn_actual_the_full_physical_horizontal_curvature_on_the_true_section_vanishes_in_every_source_chart_when_its_own_genuine_Dirac_curvature_row_vanishes_at_each_original_orbit H D σo σ os sec n un la C orient θ
    (fun q=>⟨S₀ q,K₀ q,Ef q,X q,db q,b₀ q,source q,(actual_zero_defect_fields (S₀ q) (zero q)).2.2.2.1⟩) ss (fun q=>⟨ec q,ei q⟩)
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
  intro q e ξq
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
  let b₁:=fun z:SpaceModel=>(knActualOriginalReducedSecondPotential Er (v z)).im
  have bv(z:SpaceModel)(hz:z∈O):b (e.symm z)=b₁ z:=by
    have proj:restActualGraphProjection (v z)∈e.target:=by rw [rest_actual_graph_projection_slice];exact target z hz
    have sc:=((kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e (v z) ss (ei q) proj).1.mdifferentiableAt (by simp))
    have hit:j (v z)=κ (e.symm z):=(kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e z sc).1
    change (knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (κ (e.symm z)))).im=(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (j (v z)))).im
    rw [hit]
  have bs:ContDiffOn ℝ ∞ b₁ O:=(kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω B.metric Er Φ F K src (fun z hz=>(props z hz).1) 0 hp (fun z hz=>(gap' z hz).1)).2.2.2.1
  refine ⟨O,op,hx,target,bs.congr (fun z hz=>bv z hz),?_⟩
  intro z hz J
  have ext₂:actualRecoveryRotationHalfExterior (ξ q) z=actualRecoveryRotationHalfExterior r₁ z:=by
    have component(i:Ix3):(fun y=>ξ q y i)=ᶠ[𝓝 z](fun y=>r₁ y i):=
      (op.eventually_mem hz).mono (fun y hy=>congrFun (same y hy).2 i)
    ext i j
    change (1/2:ℝ)*(fderiv ℝ (fun y=>ξ q y j) z (endUnitAxis i)-fderiv ℝ (fun y=>ξ q y i) z (endUnitAxis j))=_
    rw [(component j).fderiv_eq,(component i).fderiv_eq]; rfl
  have law:=(kn_actual_the_genuine_Killing_exterior_of_the_original_chart_reads_the_same_electric_rotation_twoform_of_the_original_shift_on_the_full_spacelike_slice_without_changing_the_Dirac_frame Ω B.metric Er Φ F K src (fun y h'=>(props y h').1) 0 d z hz hp gap' (fun i j=>(props (v z) hz).2.1 i j) (props (v z) hz).2.2 (fun i=>(ws i).mono sub) (fun y hy=>all y (sub hy))).2
  have masslaw:=(kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential Ω B.metric Er Φ F K src (fun y hy=>(props y hy).1) (v z) hz β d (hp z hz) (readcharge z hz) (gap' z hz).2).1
  change (actualSpinFrame (C.metric q z)).transpose*actualRecoveryRotationHalfExterior (ξ q) z*actualSpinFrame (C.metric q z)=b (e.symm z) • knActualPhysicalSpinFluxMatrix ((actualSpinFrame (C.metric q z)).transpose *ᵥ actualRecoveryLogDifferentialAxis (u∘e.symm) z) ∧
    (b (e.symm z))^2+sq3 ((actualSpinFrame (C.metric q z)).transpose *ᵥ ξ q z)=1-β^2-d^2
  rw [ext₂,(same z hz).1,(same z hz).2,bv z hz,gd z hz]
  exact ⟨law,masslaw⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected
