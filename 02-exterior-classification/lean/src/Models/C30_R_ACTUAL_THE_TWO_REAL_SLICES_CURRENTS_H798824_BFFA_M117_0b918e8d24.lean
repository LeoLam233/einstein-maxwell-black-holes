import TOD2_FORWARD_KN_ACTUAL_THE_RAW_SPACETIME_AND_TWO_GENUINE_SECTIONS_BUILD_ONE_HODGE_POSITIVE_PHYSICAL_METRIC_ATLAS_AT_ALL_ORBIT_POINTS_WITH_THE_SAME_CLOCK_ON_EVERY_CHART_M89
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_RATIO_AND_ITS_NATIVE_HODGE_SOURCE_BOX_HAVE_THE_IDENTICAL_ZERO_SECTION_DERIVATIVE_INCLUDING_THE_TRUE_ELECTRIC_MAGNETIC_CLOCK_AND_ALL_SPATIAL_MARKINGS_M91
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_NORMALIZED_STATIONARY_SECTION_AND_ITS_ORIGINAL_CHARTS_OWN_THE_FULL_RANK_FOR_THE_KOMAR_HODGE_SIGN_AND_EVERY_SP_H45A007F96F_M106
import TOD2_FORWARD_KN_ACTUAL_THE_FULL_ORIGINAL_SECTION_ATLAS_NEEDS_PHYSICAL_ELECTRIC_AND_CURVATURE_AND_STATIONARY_COVECTOR_SMOOTHNESS_IN_ONLY_ONE_TR_H947C4A6CAE_M108
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_POSITIVE_PHYSICAL_SECTION_CHART_AND_ITS_TWO_ORIGINAL_SLICES_GENERATE_NATIVE_REGULARITY_OF_BOTH_GLOBAL_DIRAC_HD11D42040F_M110
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_ORIGINAL_HORIZONTAL_SPACELIKE_SECTION_AND_ITS_ORIGINAL_MARKED_VOLUME_GIVE_TWO_GLOBAL_DIRAC_DIVERGENCE_FIELDS_FR_HEC336A4D1B_M106
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_PHYSICAL_ERNS_T_PRODUCT_CHART_OF_THE_REAL_HORIZONTAL_SECTION_IDENTIFIES_THE_BOTH_GLOBAL_NATIVE_DIRAC_VECTOR_GE_H0BF60AF43D_M112

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):Prop:=
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  ∀q,let e:=C.chart q
     let p:=(σ q).val
     let y:=actualAxisRepack.symm (0,e q)
     let f:=fun z:E=>extChartAt STModel p (restMassActualProductChartRead W e α z).val
     0<o.sign p (f y)*(actualChartJacobian f y).det

theorem kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (mark:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (q:OrbitSpace H.flow H.outside):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let e:=C.chart q
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    ∀N:ActualAffinePhysicalBox H' pt,N.q=e q → (∀z,(N.read z).val=s z) →
      ∀z∈N.dom,0<o.sign pt.val (N.coordinates z)*(actualChartJacobian N.coordinates z).det:=by
  intro α H' reg o e pt W s N eq read
  let f:=fun z:E=>extChartAt STModel pt.val (s z)
  have loc:N.coordinates=f:=by
    funext z
    change extChartAt STModel pt.val (N.read z).val=extChartAt STModel pt.val (s z)
    rw [read]
  apply (kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate N o).1.mp
  rw [loc,eq]
  exact mark q
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock

namespace EMClassification.Tod3.Recovery
open PairedGeometry SpinEnd
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_two_true_sections_construct_their_two_physical_Maxwell_and_curvature_currents_together_with_their_entire_Ricci_and_divergence_rooms_and_the_actual_Hodge_sign_at_every_chosen_source_mark
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let κo:=fun q=>(σo q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
    ContMDiff CutModel STModel ∞ σo → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<H.g (κo q) (mfderiv CutModel STModel κo q v) (mfderiv CutModel STModel κo q v)) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    ∃ (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (P:RestActualNativeSection C H.outside)
        (E₀ Z:RestActualSpatialDivergenceField C),
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C ∧ P.lift=κ ∧ (∀p,C.chart p=charts p ∨ C.chart p=knActualReflectedPhysicalOrbitChart (charts p)) ∧
      (∀p y,C.metric p y=knActualOriginalSectionIntrinsicMetric C κ met p y) ∧
      (∀p y i,E₀.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart p).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm B p y) i/actualHorizontalChartDensity (C.metric p) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b ∧
      (∀p,E₀.divergence p=restActualWrittenVectorDivergence C E₀.vector p (C.chart p p)) ∧
      (∀p,Z.divergence p=restActualWrittenVectorDivergence C Z.vector p (C.chart p p)) ∧
      ∀q,let e:=C.chart q
        let α:=D.a⁻¹
        let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
        let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
        let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
        let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
        ∃N:ActualAffinePhysicalBox H' pt,
          let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
          let U:=originalU Er
          let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
          let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
          let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
          let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
          let t:=Real.pi/2
          let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
          let G:=registeredAngleMetric N.metric U (fun _=>w) t
          let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
          let Rv:=registeredAngleSecond U K (fun _=>w) t
          let β:=fun z:E=>(writtenAngleQSecond (U z) t).im
          let ι:=restTimeWrittenSlice 0
          let y₀:=e q
          let he:=C.metric q
          let h:=fun v=>restMassPhysicalSpatialBlock G (ι v)
          let I:=fun v (i j:Ix3)=>(Rv (ι v) i.succ j.succ).im
          let Q:=fun v=>C₀ (ι v)
          let covX:=knActualOriginalSectionCovector C κ b q
          let X:=fun v=>(actualRecoveryTrueProductShift G (ι v)).ofLp
          let Ee:=fun v=>(E₀.vector q v).ofLp
          let Ze:=fun v=>(Z.vector q v).ofLp
          let E₂:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (I v)
          let c:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (Q v)
          let E₁:=fun v=>E₂ v-(β (ι v)/2) • c v
          let Zr:=fun v=>(h v)⁻¹ *ᵥ (Q v *ᵥ X v)
          N.q=e q ∧ (∀z,(N.read z).val=s z) ∧ ι y₀∈N.dom ∧
          ActualOriginalRotationChart N.dom N.metric Er Φ F K ∧ (∀z∈N.dom,0<1+N.metric z 0 0) ∧
          (∀v,ι v∈N.dom→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h v) u) ∧
          he=ᶠ[𝓝 y₀]h ∧ Ee=ᶠ[𝓝 y₀]E₁ ∧ Ze=ᶠ[𝓝 y₀]Zr ∧
          E₀.divergence q=actualHorizontalIntrinsicDivergence h E₁ y₀ ∧
          Z.divergence q=actualHorizontalIntrinsicDivergence h Zr y₀ ∧
          actualNativeFullScalarCurvature he y₀=actualNativeFullScalarCurvature h y₀ ∧
          (he y₀)⁻¹ *ᵥ covX y₀=X y₀:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ κo met R Ω B b so ss cc ci p₀ p₁
  obtain ⟨_,C,_,_,cm,_,rooms⟩:=kn_actual_the_physical_stationary_source_and_its_two_genuine_sections_construct_one_spatial_atlas_with_every_chart_positive_for_the_same_spacetime_Hodge_and_every_metric_slot_intrinsic H D σo σ os hs n un la charts mem so ss cc ci p₀ p₁
  have ec(p):ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source:=(rooms p).2.1
  have ei(p):ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target:=(rooms p).2.2.1
  obtain ⟨written,rank,_⟩:=kn_actual_on_every_actual_original_orbit_chart_the_normalized_clock_section_itself_pays_full_ambient_frame_rank_for_its_own_Komar_orientation_and_identifies_all_original_thin_tensor_slots_without_an_independent_rank_input H D σ hs C ss ec ei
  let P:RestActualNativeSection C H.outside:=⟨κ,fun z _=>(σ z).property,written⟩
  let o:=P.originalCorrectedKomarBook (H:=H) D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank
  have overlap(p q):ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q):=by
    intro y hy
    have src:(C.chart p).symm y∈(C.chart q).source:=hy.2
    have f:=((ei p) y hy.1).contMDiffAt ((C.chart p).open_target.mem_nhds hy.1)
    have g:=((ec q) _ src).contMDiffAt ((C.chart q).open_source.mem_nhds src)
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp y f)).contDiffWithinAt
  have sy(x:M)(u v:TVec x):met x u v=met x v u:=by
    let T:=D.a⁻¹ • H.T x
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let d:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))
    let L:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g x) T dt d) d
    change d*H.g x (L u) (L v)=d*H.g x (L v) (L u)
    exact congrArg (fun s:ℝ=>d*s) (actualMetric_symmetry H.g H.lorentz x (show TVec x from L u) (show TVec x from L v))
  have cs(p y) (_hy:y∈(C.chart p).target):(C.metric p y).transpose=C.metric p y:=by
    ext i j
    change C.metric p y j i=C.metric p y i j
    rw [cm p y]
    exact sy _ _ _
  have cΩ(p i j):ContDiffAt ℝ ∞ (fun z=>P.nativeForm Ω p z i j) (C.chart p p):=
    (kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone H D σo σ os hs n un la C p θ ss (ec p) (ei p) (rooms p).2.2.2).1 i j
  have cB(p i j):ContDiffAt ℝ ∞ (fun z=>P.nativeForm B p z i j) (C.chart p p):=
    (kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone H D σo σ os hs n un la C p θ ss (ec p) (ei p) (rooms p).2.2.2).2.1 i j
  have cb(p i):ContDiffAt ℝ ∞ (fun z=>knActualNativeSectionOneForm P b p z i) (C.chart p p):=
    (kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone H D σo σ os hs n un la C p θ ss (ec p) (ei p) (rooms p).2.2.2).2.2 i
  obtain ⟨sb,sc⟩:=kn_actual_native_true_stationary_covectors_and_two_forms_smooth_in_their_own_centered_original_charts_are_smooth_on_every_full_spatial_chart_by_their_genuine_overlap_Jacobians P B b overlap cB cb
  have sΩ:=(kn_actual_native_true_stationary_covectors_and_two_forms_smooth_in_their_own_centered_original_charts_are_smooth_on_every_full_spatial_chart_by_their_genuine_overlap_Jacobians P Ω b overlap cΩ cb).1
  obtain ⟨E₀,Z,hE,hZ,dE,dZ⟩:=kn_actual_on_one_genuine_physical_section_the_original_Komar_orientation_and_the_same_actual_projective_Maxwell_forms_supply_both_global_native_Dirac_currents_and_both_written_divergences_with_no_independent_orientation_or_vector_field H D σ θ C written rank overlap cs sb sΩ sc
  have originalMark:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C:=fun q=>(rooms q).2.2.2
  refine ⟨C,P,E₀,Z,originalMark,rfl,fun p=>(rooms p).1,cm,?_,hZ,dE,dZ,?_⟩
  · intro p y i
    rw [hE]
    rfl
  · intro q e α H' reg pt s
    obtain ⟨N,cq,read,ctr,src,pos,sp,gm,ee,zz,de,dz,ric,shift⟩:=kn_actual_the_genuine_Hodge_marked_source_chamber_of_the_original_horizontal_graph_pays_its_own_true_raised_field_and_curl_and_both_native_Riemannian_divergences_and_scalar_curvature_in_the_same_coordinates H D σo σ os hs n un la C q θ ss (ec q) (ei q) (rooms q).2.2.2 (cm q) p₁
    have ee'(v:SpaceModel):(E₀.vector q v).ofLp=(fun i=>restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm) v*
        restActualSpatialCyclicDensity (restMassActualNativeSpatialSectionPull (κ∘e.symm) B v) i/actualHorizontalChartDensity (C.metric q) v):=by
      funext i
      rw [hE]
      rfl
    have zz'(v:SpaceModel):(Z.vector q v).ofLp=(C.metric q v)⁻¹ *ᵥ
      (restMassActualNativeSpatialSectionPull (κ∘e.symm) Ω v *ᵥ ((C.metric q v)⁻¹ *ᵥ knActualOriginalSectionCovector C κ b q v)):=by
      rw [hZ]
      rfl
    have allE:=funext ee'
    have allZ:=funext zz'
    refine ⟨N,cq,read,ctr,src,pos,sp,gm,?_,?_,?_,?_,ric,shift⟩
    · filter_upwards [ee] with v hv
      exact (ee' v).trans hv
    · filter_upwards [zz] with v hv
      exact (zz' v).trans hv
    · rw [dE q]
      unfold restActualWrittenVectorDivergence
      change actualHorizontalIntrinsicDivergence (C.metric q) (fun v=>(E₀.vector q v).ofLp) (C.chart q q)=_
      rw [allE]
      exact de
    · rw [dZ q]
      unfold restActualWrittenVectorDivergence
      change actualHorizontalIntrinsicDivergence (C.metric q) (fun v=>(Z.vector q v).ofLp) (C.chart q q)=_
      rw [allZ]
      exact dz
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_two_true_sections_construct_their_two_physical_Maxwell_and_curvature_currents_together_with_their_entire_Ricci_and_divergence_rooms_and_the_actual_Hodge_sign_at_every_chosen_source_mark
