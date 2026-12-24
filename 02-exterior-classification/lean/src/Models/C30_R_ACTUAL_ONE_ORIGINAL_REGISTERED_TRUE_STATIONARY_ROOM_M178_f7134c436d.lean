import TOD2_C30R_ACTUAL_ONE_GENUINE_DIRAC_ATLAS_AND_THE_REGISTERED_ZERO_FIRST_ELECTRIC_AND_MAGNETIC_ROWS_GIVE_THE_ENTIRE_PHYSICAL_FIRST_FIELD_ON_EVER_HCC9C201248_M141
import TOD2_FORWARD_KN_ACTUAL_THE_IDENTICAL_POSITIVELY_MARKED_NATIVE_GRAPH_HAS_THE_ORIGINAL_METRIC_ALL_ANGULAR_CURVATURE_AND_ELECTRIC_SLOTS_THE_TRUE__HE5177DCCFF_M112
import integration_tod3.RestActualPhysicalGraphNativeMetricCore
import integration_tod3.ActualPeriodElimination

/-! C30R (curvature), (primitive), and Corollary rigidity. The three actual c
measurements on the section are enough: they identify one physical two-form
on its entire tangent bundle. The time components of the primitive come from
the original Ernst contractions, not from a second spacetime spin hypothesis. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux
  ChartCovariance StationaryRicci StationaryTransform StationaryRotation StationaryPrimitive KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 6000
local notation "E" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_full_physical_horizontal_curvature_on_the_true_section_vanishes_in_every_source_chart_when_its_own_genuine_Dirac_curvature_row_vanishes_at_each_original_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (sec:∀q,H.actualOrbitProjection (σ q)=q) (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:∀q,∃(S₀:ActualPairSlot)(K:M3)(Ef X db:V3)(β:ℝ),
      KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K Ef X db β ∧ S₀.c=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let B:MetricField M:=fun z=>(knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ z).1
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
      ∀(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
        ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target→
        ∀v∈e.target,restMassActualNativeSpatialSectionPull (κ∘e.symm) B v=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ B ss charts
  let kc:=((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss)
  have centered(q:OrbitSpace H.flow H.outside):
      restMassActualNativeSpatialSectionPull (κ∘(C.chart q).symm) B ((C.chart q) q)=0:=by
    let e:=C.chart q
    let α:=D.a⁻¹
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let v:=e q
    let y:=restTimeWrittenSlice 0 v
    have tar:v∈e.target:=e.map_source (C.memSource q)
    have proj:restActualGraphProjection y∈e.target:=by rw [rest_actual_graph_projection_slice];exact tar
    obtain ⟨S₀,K₀,Ef,X,db,β,src,zero⟩:=slots q
    obtain ⟨N,nq,nr,ny,rot,_,_,rows⟩:=src
    have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q N nq nr
    obtain ⟨cv,_⟩:=kn_actual_the_original_horizontal_projective_Maxwell_Gauss_book_gives_every_true_spatial_component_of_the_global_paired_electric_form_and_the_unintegrated_curvature_not_just_the_cyclic_Hodge_density_on_each_genuine_positive_source_room H D σo σ os n un lapse θ e (σ q) ss (charts q).2 N nr proper y ny proj
    let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
    let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U (Real.pi/2))
    let Hc:=N.originalCorrected (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let Ω:=actualRecoveryPrescribedNativeSpatialCurvature w U Hc y
    let G:=registeredAngleMetric N.metric U (fun _=>w) (Real.pi/2)
    let J:=knActualNativeHorizontalSpinTetrad G y
    obtain ⟨jp,_,axes,_,_,_,_,_,_,_,_,_,measure,_,_⟩:=rows
    have li:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 (by simpa only [one_mul] using jp) axes
    have cz:Ω=0:=actual_recovery_curvature_measured_in_any_invertible_real_spatial_frame_has_no_missing_components Ω (actualRecoveryNativeSpatialFrameBlock J) li
      (actual_recovery_the_native_prescribed_spatial_curvature_is_skew _ _ _ _ _ _ rot w y ny) (measure.symm.trans zero)
    have r:ContMDiffAt NativeSpaceTimeModel STModel ∞ s y:=(kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss (charts q).2 proj).1
    obtain ⟨ce,jets⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e v (r.mdifferentiableAt (by simp))
    let ev(Q:MetricField M)(a:M)(u w:E):ℝ:=Q a u w
    let col(i:Ix3):E:=mfderiv NativeSpaceModel STModel (κ∘e.symm) v (endUnitAxis i)
    let jac(i:Ix4):E:=mfderiv NativeSpaceTimeModel STModel s y (eAxis i)
    have ce':s y=(κ∘e.symm) v:=ce
    have jj(i:Ix3):jac i.succ=col i:=jets i
    apply Matrix.ext
    intro i j
    change ev B ((κ∘e.symm) v) (col i) (col j)=0
    calc
      _=ev B (s y) (jac i.succ) (jac j.succ):=by rw [ce',jj,jj]
      _=Ω i j:=cv i j
      _=0:=congrArg (fun A:M3=>A i j) cz
  intro e ei v hv
  let q:=e.symm v
  let w:=C.chart q
  have eqv:e q=v:=e.right_inv hv
  have wq:q∈w.source:=C.memSource q
  have wt:w q∈w.target:=w.map_source wq
  have E₀:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm v:=ei.contMDiffAt (e.open_target.mem_nhds hv)
  have E₁:ContMDiffAt CutModel NativeSpaceModel ∞ w q:=(charts q).1.contMDiffAt (w.open_source.mem_nhds wq)
  have E₂:ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w q):=(charts q).2.contMDiffAt (w.open_target.mem_nhds wt)
  have tr:=((contMDiffAt_iff_contDiffAt.mp (E₁.comp v E₀)).differentiableAt (by simp))
  have gram:=rest_mass_actual_native_section_metric_overlap_from_actual_maps κ B e w q
    ⟨e.map_target hv,wq⟩ (eqv.symm ▸ kc.contMDiffAt.comp v E₀) (kc.contMDiffAt.comp _ E₂) (eqv.symm ▸ tr)
  rw [eqv] at gram
  rw [gram]
  change (actualSpatialTransferMatrix (fderiv ℝ (w∘e.symm) v)).transpose*
    restMassActualNativeSpatialSectionPull (κ∘w.symm) B (w q)*actualSpatialTransferMatrix (fderiv ℝ (w∘e.symm) v)=0
  rw [centered q,Matrix.mul_zero,Matrix.zero_mul]

theorem kn_actual_the_genuine_original_stationary_room_transports_its_entire_zero_clock_spatial_primitive_measurement_to_all_times_and_all_sixteen_components_without_a_second_curvature_read
    (O:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (R:ActualOriginalRotationChart O g Er Φ F K)
    (safe:∀z∈O,0<1+g z 0 0):
    let U:=originalU Er
    let Δ:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g Δ
    let Θ:=registeredPrimitiveTheta U K 0
    (∀v,restTimeWrittenSlice 0 v∈O→∀i j:Ix3,realExteriorChart w (restTimeWrittenSlice 0 v) i.succ j.succ=(Θ (restTimeWrittenSlice 0 v) i.succ j.succ).re) →
    (∀i,ContDiffOn ℝ ∞ (fun y=>w y i) O) ∧ (∀y,w y 0=1-Δ y) ∧
      ∀z∈O,dOne (dChartOne (fun y=>realToComplexSlot (w y)) z)=Θ z:=by
  intro U Δ w Θ base
  obtain ⟨ws,tm,full⟩:=actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive O g Er Φ F K R (fun a ha=>(safe a ha).ne')
  refine ⟨ws,tm,full ?_⟩
  have us:translationInvariantOn (eAxis 0) U O:=fun t x hx hh=>congrArg (fun a:ℂ=>(1-a)/2) (R.ernst.ernstStationary t x hx hh)
  have ds:translationInvariantOn (eAxis 0) Δ O:=fun t x hx hh=>congrArg (fun a:ℂ=>Complex.normSq (chiAngle a (Real.pi/2))) (us t x hx hh)
  have st(i:Ix4):translationInvariantOn (eAxis 0) (fun y=>w y i) O:=by
    intro a x hx hh
    refine Fin.cases (congrArg (fun z:ℝ=>1-z) (ds a x hx hh)) (fun j=>?_) i
    change -(Δ _/(1+g _ 0 0))*g _ 0 j.succ=_
    have t₀:g (x+a • eAxis 0) 0 0=g x 0 0:=R.gStationary 0 0 a x hx hh
    have tⱼ:g (x+a • eAxis 0) 0 j.succ=g x 0 j.succ:=R.gStationary 0 j.succ a x hx hh
    rw [ds a x hx hh,t₀,tⱼ];rfl
  have dws(i j:Ix4):translationInvariantOn (eAxis 0) (fun y=>realExteriorChart w y i j) O:=by
    intro t x hx ht
    let L:=fun a:Ix4=>actual_translationInvariant_fderiv (eAxis 0) (fun z=>w z a) O R.ernst.isOpen (st a) ((ws a).differentiableOn (by simp)) t x hx ht
    exact congrArg₂ (fun u v:ℝ=>u-v) (congrArg (fun c:E→L[ℝ]ℝ=>c (eAxis i)) (L j)) (congrArg (fun c:E→L[ℝ]ℝ=>c (eAxis j)) (L i))
  have ths(i j:Ix4):translationInvariantOn (eAxis 0) (fun z=>(Θ z i j).re) O:=by
    intro t x hx ht
    change (registeredPrimitiveTheta U K 0 (x+t • eAxis 0) i j).re=(registeredPrimitiveTheta U K 0 x i j).re
    rw [actual_originalTheta_real_slots,actual_originalTheta_real_slots]
    have uc:registeredChiParameter U (x+t • eAxis 0) 0=registeredChiParameter U x 0:=congrArg (fun a:ℂ=>denominator a (0:ℂ)) (us t x hx ht)
    have kc:K (x+t • eAxis 0) i j=K x i j:=R.ernst.Hstationary i j t x hx ht
    rw [uc,kc]
  intro z hz i j
  let π:=restActualGraphProjection
  let v:=π z
  let y:=restTimeWrittenSlice 0 v
  have back:y+z 0 • eAxis 0=z:=by
    apply PiLp.ext;intro a;refine Fin.cases ?_ (fun k=>?_) a
    · change y 0+z 0*1=z 0
      rw [(rest_time_written_slice_reads 0 v 0).1,zero_add,mul_one]
    · have col:y k.succ=z k.succ:=((rest_time_written_slice_reads 0 v k).2).trans (rest_actual_graph_projection_reads z k)
      change y k.succ+z 0*(if k.succ=(0:Ix4) then (1:ℝ) else 0)=z k.succ
      rw [col];simp
  have y0:y=gaugeTimeProjection (axisRead 0) (eAxis 0) z:=by
    rw [gaugeTimeProjection_slot]
    change y=z-z 0 • eAxis 0
    exact eq_sub_of_add_eq back
  have hy:y∈O:=y0.symm ▸ R.ernst.project z hz
  have ht:y+z 0 • eAxis 0∈O:=back.symm ▸ hz
  simpa only [back] using ((dws i.succ j.succ (z 0) y hy ht).trans
    ((base v hy i j).trans (ths i.succ j.succ (z 0) y hy ht).symm))

theorem kn_actual_the_two_genuine_sections_and_a_zero_cost_of_their_own_registered_Dirac_slots_produce_the_explicit_canonical_spacetime_primitive_of_the_actual_physical_Theta_on_the_whole_stationary_room_over_every_point_of_the_original_half
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (sec:∀q,H.actualOrbitProjection (σ q)=q) (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:∀q,∃(S₀:ActualPairSlot)(K:M3)(Ef X db:V3)(β:ℝ),
      KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K Ef X db β ∧ defectQuadratic S₀=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun z=>α*D.electric z
    let b:=fun z=>α*D.magnetic z
    let ψ:=fun z=>α^2*D.twist z
    let T₀:=actualPhysicalTheta H' o a b ψ 0
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    ∀q,let e:=C.chart q
       let p:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
       let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
       ∃P:ActualAffinePhysicalBox H' p,
         let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
         let Δ:=registeredAngleD U (Real.pi/2)
         let w:=actualRecoveryNativeGaugeFromOldMetric P.metric Δ
         P.q=e q ∧ restTimeWrittenSlice 0 (e q)∈P.dom ∧ P.dom⊆restActualGraphProjection ⁻¹' e.target ∧
           (∀z,(P.read z).val=s z) ∧ (∀i,ContDiffOn ℝ ∞ (fun z=>w z i) P.dom) ∧
           (∀z,w z 0=1-Δ z) ∧
           (∀z∈P.dom,dOne (dChartOne (fun y=>realToComplexSlot (w y)) z)=
             registeredPrimitiveTheta U (P.originalCorrected a b) 0 z) ∧
           ∀z∈P.dom,∀i j:Ix4,realExteriorChart w z i j=
             restMassActualNativeSpacetimeTensorPull s T₀ z i j:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ α H' reg o a b ψ T₀ met ss charts cm
  have cz:=kn_actual_the_full_physical_horizontal_curvature_on_the_true_section_vanishes_in_every_source_chart_when_its_own_genuine_Dirac_curvature_row_vanishes_at_each_original_orbit H D σo σ os sec n un lapse C orient θ
    (fun q=>by obtain ⟨S₀,K,Ef,X,db,β,m,h⟩:=slots q;exact ⟨S₀,K,Ef,X,db,β,m,(actual_zero_defect_fields S₀ h).2.2.2.1⟩) ss charts
  intro q e p s
  obtain ⟨P,Pq,scope,center,rd,src,gap,_,rows⟩:=kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections H D σo σ os sec n un lapse C q θ ss (charts q).1 (charts q).2 (orient q) (cm q)
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let U:=originalU Er
  let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))
  let K:=P.originalCorrected a b
  have base(v:SpaceModel)(hv:restTimeWrittenSlice 0 v∈P.dom)(i j:Ix3):
      realExteriorChart w (restTimeWrittenSlice 0 v) i.succ j.succ=(registeredPrimitiveTheta U K 0 (restTimeWrittenSlice 0 v) i.succ j.succ).re:=by
    have tv:v∈e.target:=by simpa only [mem_preimage,rest_actual_graph_projection_slice] using scope hv
    have x:actualRecoveryPrescribedNativeSpatialCurvature w U K (restTimeWrittenSlice 0 v) i j=0:=
      ((rows v hv).2.1 i j).symm.trans (congrArg (fun L:M3=>L i j) (cz e (charts q).2 v tv))
    exact sub_eq_zero.mp x
  obtain ⟨ws,tm,all⟩:=kn_actual_the_genuine_original_stationary_room_transports_its_entire_zero_clock_spatial_primitive_measurement_to_all_times_and_all_sixteen_components_without_a_second_curvature_read P.dom P.metric Er _ _ K src gap base
  refine ⟨P,Pq,center,scope,rd,ws,tm,all,?_⟩
  have positive:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q P Pq rd
  intro z hz i j
  have old:P.originalErnst a b ψ z=Er z:=by
    let x:=s z
    have tt:P.metric z 0 0=α^2*H.g x (H.T x) (H.T x):=by
      rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P z hz]
      change H.g (P.read z).val (α • H.T (P.read z).val) (α • H.T (P.read z).val)=_
      rw [rd,(H.g x (α • H.T x)).map_smul,(H.g x).map_smul]
      change α*(α*H.g x (H.T x) (H.T x))=_;ring
    change Complex.mk (-P.metric z 0 0-(a (P.read z).val)^2-(b (P.read z).val)^2) (ψ (P.read z).val)=_
    rw [rd,tt]
    have parts (r i:ℝ):Complex.mk r i=(r:ℂ)+Complex.I*(i:ℂ):=by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    exact parts _ _
  have θread:=P.physicalTheta_reads_registered o positive a b ψ 0 z hz i j
  have ueq:originalU (P.originalErnst a b ψ) z=U z:=congrArg (fun f:ℂ=>(1-f)/2) old
  have realTheta:(registeredPrimitiveTheta U K 0 z i j).re=(registeredPrimitiveTheta (originalU (P.originalErnst a b ψ)) K 0 z i j).re:=by
    rw [actual_originalTheta_real_slots,actual_originalTheta_real_slots]
    exact congrArg (fun c:ℂ=>(0-1:ℝ)*((denominator c 0).re*(K z i j).re+(denominator c 0).im*(K z i j).im)) ueq.symm
  have pull:P.pullOriginal T₀ z=restMassActualNativeSpacetimeTensorPull s T₀ z:=by
    rw [←show (fun v:E=>(P.read v).val)=s from funext rd]
    exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P T₀ z hz
  have dv:=congrArg (fun L:Two=>(L i j).re) (all z hz)
  rw [actual_realEmb_exterior w z (fun k=>((ws k z hz).contDiffAt (src.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)) i j] at dv
  exact dv.trans (realTheta.trans (θread.symm.trans (congrArg (fun L:FourMatrix=>L i j) pull)))
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_physical_horizontal_curvature_on_the_true_section_vanishes_in_every_source_chart_when_its_own_genuine_Dirac_curvature_row_vanishes_at_each_original_orbit
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_genuine_sections_and_a_zero_cost_of_their_own_registered_Dirac_slots_produce_the_explicit_canonical_spacetime_primitive_of_the_actual_physical_Theta_on_the_whole_stationary_room_over_every_point_of_the_original_half
