import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_BOOK_CLASSIFY_BOTH_PHYSICAL_KERR_NEWMAN_AND_ALL_STATIC_DYONIC_ENDS_WITH_ONE_ORIGINAL_RADIAL_SOLUTION_M408_R2
import integration_tod3.SpinActualTheSameZeroDefectTurnsItsAlreadyBoundedOriginalScalarCurvatureIntoTheNativeElectricLengthBudget

/-! The Gauss atlas, the original fields, and the improved spin germs
are inputs of the recognition, not recreated. The zero case determines
one radial gap and the actual harmonic logarithm in those very charts.
The non-MP alternative then develops the same quotient, fixes its scale
and signed rotation by the original ADM and Maxwell data, and produces
the actual Kerr–Newman classification. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix Tod4 RestHarmonic PairedGeometry SpinEnd SpinClifford
  ChartCovariance StationaryRicci StationaryRotation StationaryTransform SpatialChartCovariance KNConverse SwitchedFlux
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 16000000

private theorem continuous_of_written_real_field {B:Type*} [TopologicalSpace B]
    (C:ActualSpatialMetricAtlas B) (f:B→ℝ) (h:restActualSpatialWrittenSmooth C f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro q
  let e:=C.chart q
  have mem:q∈e.source:=C.memSource q
  have ht:e q∈e.target:=e.map_source mem
  have cont:ContinuousAt ((f∘e.symm)∘e) q:=
    ((h q).continuousOn.continuousAt (e.open_target.mem_nhds ht)).comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds mem))
  have lim:Tendsto ((f∘e.symm)∘e) (𝓝 q) (𝓝 (f q)):=by
    simpa only [Function.comp_apply,e.left_inv mem] using cont.tendsto
  exact lim.congr' ((e.open_source.eventually_mem mem).mono fun y hy=>congrArg f (e.left_inv hy))

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_measured_zero_Gauss_book_and_its_same_improved_spinors_supply_the_original_harmonic_log_and_recognize_the_non_MP_spacetime_without_reselecting_any_native_chart_or_physical_field
    {I:Type*} [Fintype I] (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (mass:0<D.sameADMMass)
    (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (pADM:NNReal) (pAD:pADM<1) (lip:LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
    (Inn:I→ℕ→Set (OrbitSpace H.flow H.outside)) (Out:ℕ→Set (OrbitSpace H.flow H.outside))
    (td:∀i,Antitone (Inn i)) (od:Antitone Out) (opened:∀i n,IsOpen (Inn i n))
    (lives:∀i n,(Inn i n).Nonempty) (dis:∀i j,i≠j→∀n,Disjoint (Inn i n) (Inn j n))
    (core:∀n,IsCompact ((⋃i,Inn i n)∪Out n)ᶜ)
    (high:∀k:ℝ,∃n,∀x∈Out n,k<knActualPhysicalOriginalRadialPotential H D x)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) {t R:OrbitSpace H.flow H.outside→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁:ActualHorizontalPairedFirstGeometry G)
    (physical:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q
      (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (zero:∀q,defectQuadratic (G.S q)=0) (rb:∃B:ℝ,0≤B ∧ ∀q,|R q|≤B)
    (spin:∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q)) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    let u:=fun q=>Real.log (p q+N q)
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀w:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q w)=0) →
    (∀q,0<N q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).n=N q) →
    ∀ (inner:ℕ→OrbitSpace H.flow H.outside), Tendsto (N∘inner) atTop (𝓝 0) →
    (∀i (ε:ℝ),0<ε→∃n,∀x∈Inn i n,N x<ε) →
    (∀q,G₁.K q=0 ∧ E.divergence q=0) ∧
    ∃d:ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      (∀q y,y∈(C.chart q).target→
        HasFDerivAt (u∘(C.chart q).symm)
          ((N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p∘(C.chart q).symm) y) y ∧
        actualRecoveryDensityLaplace (C.metric q) (u∘(C.chart q).symm) y=0) ∧
      ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:I,True) ∧
        ∃k:KNParameters,k.mass=D.sameADMMass ∧ k.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
          (k.degenerate↔d=0) ∧ k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
          MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  let _ : T2Space (OrbitSpace H.flow H.outside) := H.actualOutsideOrbitT2
  let _ : SimplyConnectedSpace (OrbitSpace H.flow H.outside) := rest_mass_actual_original_B_simply_connected H τ D
  intro κ met N p u V far Qe Qm charge β phase unit orth np ss spacelike ec ei cm pr nr inner trace low
  let Q:=OrbitSpace H.flow H.outside
  have hpEq:(fun q=>(G.S q).p)=p := funext pr
  have hnEq:(fun q=>(G.S q).n)=N := funext nr
  have pc:restActualSpatialWrittenSmooth C p := hpEq ▸ G₁.pSmooth
  have nc:restActualSpatialWrittenSmooth C N := hnEq ▸ G₁.nSmooth
  have dp₀:=G₁.potential
  have dn₀:=G₁.lapse
  rw [hpEq] at dp₀
  rw [hnEq] at dn₀
  have logRead : (fun x:OrbitSpace H.flow H.outside=>Real.log ((G.S x).p+(G.S x).n))=u := by
    funext x
    change Real.log ((G.S x).p+(G.S x).n)=Real.log (p x+N x)
    rw [pr x,nr x]
  have patch:∀q,Nonempty (ActualLocalImprovedLimitAtPoint C u q) := logRead ▸ spin
  have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
    H D σ C ss ec ei spacelike cm).2
  have target(q:Q):C.chart q q∈(C.chart q).target:=(C.chart q).map_source (C.memSource q)
  obtain ⟨praw,conn,farRaw⟩:=
    kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ hs mass
  have farP:∀b:ℝ,∃q,b<p q:=by
    intro b
    obtain ⟨q,hq⟩:=farRaw b
    exact ⟨q,hq.trans_le (congrFun praw q).le⟩
  have erased(q:Q):=(actual_zero_defect_fields _ (zero q))
  obtain ⟨kv,d,dn,rad,logJet,lowered⟩:=
    kn_actual_the_physical_unreflected_Gauss_and_Killing_data_of_a_genuine_finite_face_choose_the_global_radial_logarithm_and_metric_Maxwell_gradient_without_a_cylinder_exhaustion_or_any_separate_unsigned_gap_equation
      conn G G₁.K G₁.Ksq p N (fun q=>⟨pr q,nr q⟩) dp₀ dn₀
      (fun q=>(gram q _ (target q)).1) (fun q=>(gram q _ (target q)).2)
      erased pc nc np inner trace (farP 0)
  have gap(q:Q):0<p q+N q ∧ p q^2-N q^2=d^2:=⟨add_pos (rad q).2 (np q),(rad q).1⟩
  have us:restActualSpatialWrittenSmooth C u:=fun q=>
    ((pc q).add (nc q)).log fun y _=>(gap ((C.chart q).symm y)).1.ne'
  have sameCenter(q:Q):
      (E.vector q (C.chart q q)).ofLp =
        actualRecoveryGradient (C.metric q) (u∘(C.chart q).symm) (C.chart q q) := by
    let y := C.chart q q
    let h := C.metric q y
    let w := (E.vector q y).ofLp
    let ξ : Tangent := fun i=>fderiv ℝ (u∘(C.chart q).symm) y (endUnitAxis i)
    have hξ:h.mulVec w=ξ := by
      funext i
      change (∑ j:Ix3,h i j*E.vector q y j)=fderiv ℝ (u∘(C.chart q).symm) y (endUnitAxis i)
      rw [(logJet q y (target q)).fderiv]
      exact (lowered q y (target q) i).symm
    have hdet:IsUnit h.det := isUnit_iff_ne_zero.mpr (C.metricPositive q y (target q)).ne'
    change w=h⁻¹.mulVec ξ
    calc
      w=(h⁻¹*h).mulVec w := by rw [Matrix.nonsing_inv_mul h hdet,Matrix.one_mulVec]
      _=h⁻¹.mulVec (h.mulVec w) := by rw [Matrix.mulVec_mulVec]
      _=h⁻¹.mulVec ξ := congrArg (fun v:Tangent=>h⁻¹.mulVec v) hξ
  have lap:=kn_actual_zero_intrinsic_divergence_of_the_same_original_gradient_field_pays_the_written_density_harmonic_equation_on_every_true_native_chart
    C u us E sameCenter (fun q=>(kv q).2)
  refine ⟨kv,d,dn,rad,fun q y hy=>⟨logJet q y hy,lap q y hy⟩,?_⟩
  intro nonMP
  obtain ⟨B,Bb,cap⟩:=rb
  obtain ⟨L,Ln,electric⟩:=
    G.actual_after_zero_defect_every_bound_on_its_already_measured_scalar_gives_the_electric_budget_on_the_same_original_half zero B Bb cap
  have dP(q:Q):actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=N q • G.fE q:=by
    have dp:=dp₀ q
    change actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=_ at dp
    rw [nr q,(erased q).2.2.2.2] at dp
    have c0:cross3 (G.X q) 0=0:=by ext i;fin_cases i <;> simp [cross3]
    rwa [c0,sub_zero] at dp
  have smooth(q:Q):
      ContDiffAt ℝ ∞ (p∘(C.chart q).symm) (C.chart q q) ∧
        ContDiffAt ℝ ∞ (N∘(C.chart q).symm) (C.chart q q) :=
    ⟨(pc q).contDiffAt ((C.chart q).open_target.mem_nhds (target q)),
      (nc q).contDiffAt ((C.chart q).open_target.mem_nhds (target q))⟩
  obtain ⟨axial,Y,loc,whole⟩:=
    kn_actual_the_non_MP_alternative_of_the_same_two_original_sections_and_the_actual_zero_Dirac_book_produces_one_conformal_development_and_the_full_parallel_electric_Hessian_in_every_original_physical_room
      H D mass s sc sp σo σ os hs n un la ν C orient θ d G.S G₁.K G.fE G.X G.db G.b physical zero
      phase nonMP ss ec ei unit orth np gap cm (fun q z hz=>(gram q z hz).2) dP smooth
      (fun q=>(rad q).2) ⟨L,Ln,fun q _=>electric q⟩ ⟨inner,trace⟩ patch
  obtain ⟨one,μ,c,mp,energy,r,ex,logEx⟩:=
    kn_actual_a_parallel_original_electric_potential_and_its_unbounded_far_value_determine_the_positive_intrinsic_radius_and_unique_genuine_inner_end_without_any_cartesian_or_angular_normalization_of_the_end
      C (inner 0) p N d dn (fun q=>(rad q).2) np (fun q=>(rad q).1)
      (continuous_of_written_real_field C p pc) (continuous_of_written_real_field C N nc) farP
      Inn Out td od opened lives dis core low high Y loc us
      (fun q z hz=>(gram q z hz).1) (fun q z hz=>(gram q z hz).2)
      (fun q z hz=>⟨(whole q z hz).1,(whole q z hz).2.1⟩) (fun q z hz=>(whole q z hz).2.2)
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  let a:=fun q=>dot3 (G.fE q) (G.X q)
  have center(q:Q):∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) w:=
    (gram q _ (target q)).2
  have jet(q:Q):HasFDerivAt (u∘(C.chart q).symm) ((N q)⁻¹ • fderiv ℝ (p∘(C.chart q).symm) (C.chart q q)) (C.chart q q):=by
    have J:=logJet q _ (target q)
    change HasFDerivAt (u∘(C.chart q).symm)
      ((N ((C.chart q).symm (C.chart q q)))⁻¹ • fderiv ℝ (p∘(C.chart q).symm) (C.chart q q)) (C.chart q q) at J
    rwa [(C.chart q).left_inv (C.memSource q)] at J
  have frame:∀q,EqOn (a∘(C.chart q).symm) (actualRecoveryAxialElectricRead (u∘(C.chart q).symm) (actualNativeRaiseCovector (C.metric q) (ξ q))) (C.chart q).target:=
    (kn_actual_the_Cartan_quantity_measured_in_the_one_chosen_true_Dirac_frame_at_each_original_orbit_is_literally_the_intrinsic_axial_scalar_of_the_same_section_and_is_its_actual_native_shift_contraction_on_the_entire_target_of_every_other_chart
      H D σ hs ν C θ G.S G₁.K G.fE G.X G.db G.b physical ss ec ei unit orth np center dP jet us).2
  have tang(q z)(hz:z∈(C.chart q).target):actualRecoveryAxialElectricRead (u∘(C.chart q).symm) (actualNativeRaiseCovector (C.metric q) (ξ q)) z=0:=
    (frame q hz).symm.trans (axial _)
  have fixed:=kn_actual_the_same_two_original_sections_and_one_zero_Dirac_mark_at_each_orbit_give_the_physical_shift_its_smooth_Killing_equation_at_every_point_of_every_fixed_spatial_chart_before_a_model_or_local_spin_frame_is_chosen
    H D σo σ os hs n un la C orient θ G.S G₁.K G.fE G.X G.db G.b physical zero ss ec ei cm center
  have kp:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp ss
  have price(q z)(hz:z∈(C.chart q).target):(C.metric q z).transpose=C.metric q z ∧ ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q z) w:=
    ⟨Matrix.ext fun i j=>(gram q z hz).1 j i,(gram q z hz).2⟩
  obtain ⟨F,Fread⟩:=ex
  obtain ⟨e,full,scope,eY,ef,ei₀,v,speed,_R,vel,vs,_det,rot,germs⟩:=
    kn_actual_the_complete_developed_original_exterior_and_its_intrinsic_stationary_shift_determine_the_smooth_global_metric_rotation_and_all_three_unscaled_polar_germs_without_a_shell_chart_or_a_Killing_field_as_input
      C (inner 0) Y c μ (μ*d) mp (mul_nonneg mp.le dn) u κ met (fun z=>D.a⁻¹ • H.T z)
      (fun q=>kp.contMDiffAt.mdifferentiableAt (by simp)) ec ei
      (fun q=>by change dist (Y q) c=μ*Real.exp (Real.log (p q+N q)); rw [Real.exp_log (gap q).1];exact r q)
      F Fread us price (fun q z hz=>⟨(whole q z hz).1,(whole q z hz).2.1⟩) fixed tang
  have mag:=kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected
    H D mass s sc sp σo σ os hs n un la ν C orient θ d G.S G₁.K G.fE G.X G.db G.b physical zero
    phase ss ec ei unit orth np gap cm (fun q z hz=>(gram q z hz).2)
  have mark(q:Q):restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart q).symm) (C.chart q q)=1:=by
    obtain ⟨_,_,_,_,_,_,_,sign,_⟩:=kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections
      H D σo σ os hs n un la C q θ ss (ec q) (ei q) (orient q) (cm q)
    exact sign.self_of_nhds
  obtain ⟨ε,hand,sgn,height,balance,_⟩:=
    kn_actual_on_one_connected_physical_round_development_the_true_induced_spacetime_Hodge_sign_is_exactly_the_pseudoscalar_sign_in_the_signed_rotating_Ernst_potential_even_when_the_rotation_vanishes
      H D.orientation κ kp (fun q=>(σ q).property) C (inner 0) e c v (μ*d) μ β d (mul_nonneg mp.le dn)
      mp full scope ei₀ ec ei mark (fun q=>(V q).im) u ξ
      (fun q=>price q _ (target q)) (fun q i=>((fixed q _ (target q)).1 i).differentiableAt (by simp)) germs mag
  let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) met (fun z=>D.a⁻¹ • H.T z) (u∘e.symm)
  obtain ⟨axis,det,polar⟩:=
    kn_actual_the_global_signed_original_Ernst_height_itself_and_the_true_angular_shift_select_a_single_polar_frame_even_on_the_equator_and_axes_and_return_exactly_the_same_nonnegative_dimensionful_spin_component
      e c v X (fun q=>(V q).im) μ d speed ε mp dn vel vs hand scope rot.1 height
  have measured:=kn_actual_the_intrinsic_non_MP_shell_length_is_the_measured_original_ADM_mass_from_the_actual_value_monopole_alone_and_the_genuine_same_point_horizontal_eikonal_energy
    H D mass s sc sp σo σ os hs n un la ν C orient θ d G.S G₁.K G.fE G.X G.db G.b physical dn μ mp zero phase
    ss ec ei unit orth np gap cm (fun q z hz=>(gram q z hz).2)
    (fun q=>(gram q _ (target q)).1) us energy
  subst μ
  have capped(q:Q):sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))≤1:=by
    obtain ⟨O,_,here,_,_,cell⟩:=mag q
    have h:=(cell _ here).2
    change ((V ((C.chart q).symm (C.chart q q))).im)^2+
      sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))=1-β^2-d^2 at h
    linarith only [h,sq_nonneg ((V ((C.chart q).symm (C.chart q q))).im),sq_nonneg β,sq_nonneg d]
  have vanish(q:Q):(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0:=by
    obtain ⟨_,ea,bb,_,mb⟩:=erased q
    exact ⟨ea,bb,mb⟩
  obtain ⟨Log,logPolarRead⟩:=logEx
  have cart(q:Q):(Log q).1.val=u q-Real.log (actualRoundLapseScale d) ∧
      (Log q).2.val=Real.exp (-(Log q).1.val) • ((D.sameADMMass*actualRoundLapseScale d)⁻¹ • (e q-c)):=by
    rw [eY]
    exact logPolarRead q
  have hGram(y:SpaceModel)(hy:y∈e.target):
      let q:=e.symm y
      let j:=actualChartJacobian (C.chart q∘e.symm) y
      j.transpose*C.metric q (C.chart q q)*j=(D.sameADMMass^2/dist y c^2) • (1:SpinRealMatrix):=by
    intro q j
    exact (germs q y ⟨hy,C.memSource q⟩).1
  have budget:D.sameADMMass^2*speed^2=1-β^2-d^2:=by rw [vs];exact balance
  obtain ⟨k,km,_ang,kr,extremal,el,ma,ident,concl⟩:=
    kn_actual_a_single_logarithmic_development_at_the_measured_original_mass_and_the_real_signed_Killing_axis_force_the_public_global_Kerr_Newman_classification_without_specifying_any_four_dimensional_chart_any_Kerr_fields_or_any_charge_phase_at_the_axes
      H D σo σ os hs n un la C orient θ G.S G₁.K G.fE G.X G.db G.b physical vanish
      mass s sc sp pADM pAD lip speed d ε vel dn hand c axis det (inner 0) Log e full N
      (fun q=>⟨(rad q).2,np q,(rad q).1⟩) cart ss ef ei₀ ec ei sgn phase budget cm
      (fun q=>⟨(gram q _ (target q)).1,(gram q _ (target q)).2,capped q⟩)
      hGram (fun ρ a φ gt=>⟨(polar ρ a φ gt).2.1,(polar ρ a φ gt).2.2.1,(polar ρ a φ gt).2.2.2.2⟩)
  exact ⟨one,k,km,kr,extremal,el,ma,ident,concl⟩

#print axioms the_actual_measured_zero_Gauss_book_and_its_same_improved_spinors_supply_the_original_harmonic_log_and_recognize_the_non_MP_spacetime_without_reselecting_any_native_chart_or_physical_field
end
end EMClassification.Tod3.Recovery

