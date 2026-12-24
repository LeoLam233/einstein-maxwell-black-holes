import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/- All objects here use the same physical section, the same original
metric and duality-unrotated original Maxwell tensor. The source is
a positive scalar branch, its actual native h and lapse, and the one
measured geometric Dirac cost; it has no primitive, lapse derivative,
tensor rank identity, pure-field statement, or target model in it. -/
def ActualRecoveryMeasuredOriginalPositiveStaticNode
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) : Prop :=
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W₀:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:SpaceTimeModel=>(restMassActualProductChartRead W₀ e D.a⁻¹ v).val
    let y:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W₀ e D.a⁻¹) z.val
    let n:=fun v:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection v)))
    let E:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Fold:=actualRecoveryNativeOriginalComplexTensor s E (actualOrientedDual D.orientation H.g E)
    let gold:=restMassActualNativeSpacetimeTensorPull s H.g
    ∃(Ω:Set SpaceTimeModel) (Er Φ:SpaceTimeModel→ℂ) (Cor:SpaceTimeModel→Two) (sg β d₀:ℝ),
    let t:=Real.pi/2
    let U:=originalU Er
    let w:=actualRecoveryNativeGaugeFromOldMetric gold (registeredAngleD U t)
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric gold U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ Fold Cor W t)
    let F₂:=readRealTwo (registeredAngleSecond U Cor W t)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U Cor
    let N:=restMassTrueGraphLapse G
    let X:=actualRecoveryTrueProductShift G
    let h:=restMassPhysicalSpatialBlock G
    let p:=fun a=>actualRecoveryOriginalNativePotentialP (U a)
    let b:=fun a=>actualRecoveryOriginalNativePotentialB (U a)
    ActualOriginalRotationChart Ω gold Er Φ Fold Cor ∧ y∈Ω ∧ (∀a∈Ω,0<1+gold a 0 0) ∧
      (sg=1 ∨ sg= -1) ∧ 0≤β ∧ d₀=0 ∧ 1-β^2-d₀^2=0 ∧ Φ y=β*U y ∧ N=ᶠ[𝓝 y] n ∧ h y=A.metric q (e q) ∧
      (∀a∈Ω,MetricConnectionAt G a) ∧ (∀a∈Ω,∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h a) v) ∧
      (∀a∈Ω,0<p a ∧ (p a)^2-(N a)^2=d₀^2 ∧ spinPhysicalQuadratic (h a) (X a).ofLp+(b a)^2=1-β^2-d₀^2) ∧
      ∀a∈Ω,actualRecoveryNativeMeasuredPositiveStaticBook G F₁ F₂ Ω₀ sg a

theorem actual_recovery_the_one_original_physical_book_forces_every_native_positive_static_metric_and_field_slot
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → ContDiffOn ℝ ∞ (u ∘ e.symm) e.target →
    ActualRecoveryMeasuredOriginalPositiveStaticNode H D σ A u θ z → actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e σs es ei us src
  let W₀:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun v:SpaceTimeModel=>(restMassActualProductChartRead W₀ e D.a⁻¹ v).val
  let y:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W₀ e D.a⁻¹) z.val
  let n:=fun v:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection v)))
  let E:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Fold:=actualRecoveryNativeOriginalComplexTensor s E (actualOrientedDual D.orientation H.g E)
  let gold:=restMassActualNativeSpacetimeTensorPull s H.g
  obtain ⟨Ω,Er,Φ,Cor,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,hs,conn,pos,sc,book⟩:=src
  let t:=Real.pi/2
  let U:=originalU Er
  let δ:=registeredAngleD U t
  let w:=actualRecoveryNativeGaugeFromOldMetric gold δ
  let W:=fun _:ℝ=>w
  let G:=registeredAngleMetric gold U W t
  let F₁:=readRealTwo (registeredAngleFirst U Φ Fold Cor W t)
  let F₂:=readRealTwo (registeredAngleSecond U Cor W t)
  let N:=restMassTrueGraphLapse G
  let X:=actualRecoveryTrueProductShift G
  let h:=restMassPhysicalSpatialBlock G
  let p:=fun a=>actualRecoveryOriginalNativePotentialP (U a)
  let b:=fun a=>actualRecoveryOriginalNativePotentialB (U a)
  let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U Cor
  have R₀:ActualOriginalRotationChart Ω gold Er Φ Fold Cor:=R
  have hΩ:y∈Ω:=hy
  have germ₀:N=ᶠ[𝓝 y] n:=germ
  have norm (a:SpaceTimeModel) (ha:a∈Ω):U a≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω gold Er Φ Fold Cor R₀ a ha (safe a ha)
  have almost:∀ᶠ a in 𝓝 y,U a≠0 ∧ 0<N a ∧ 0<p a ∧ (p a)^2-(N a)^2=d₀^2 ∧ (b a)^2≤1-β^2-d₀^2:=by
    filter_upwards [R₀.ernst.isOpen.mem_nhds hΩ,germ₀] with a ha hn
    obtain ⟨positive,root,balance⟩:=sc a ha
    have hh:spinPhysicalQuadratic (h a) (X a).ofLp+(b a)^2=1-β^2-d₀^2:=balance
    have bb:=actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric (h a) (X a) (b a) (pos a ha) (hh.trans cz)
    refine ⟨norm a ha,hn.symm ▸ Real.exp_pos _,positive,root,?_⟩
    rw [bb.2,cz];norm_num
  obtain ⟨real,pN,_,_⟩:=actual_recovery_native_potential_components_and_positive_original_static_scalar_identities_force_the_real_phase_germ U N y β d₀ βn d0 cz almost
  have phase:=actual_recovery_the_second_Ernst_potential_generates_its_own_native_p_b_phase (U y) (norm y hΩ)
  obtain ⟨ws,wt,wc⟩:=actual_recovery_the_true_native_positive_spin_cost_forces_the_entire_original_primitive Ω gold Er Φ Fold Cor R₀ safe sg sign conn pos book
  have R₁:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω gold Er Φ Fold Cor R₀ w ws (fun a _=>wt a) wc y hΩ (norm y hΩ)
  have dn:δ y≠0:=by change Complex.normSq (chiAngle (U y) (Real.pi/2))≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr (norm y hΩ)).ne'
  have gauge (i:Ix3):w y i.succ= -δ y*(∑a:Ix3,h y i a*X y a):=by
    have read:G y 0 i.succ=∑a:Ix3,h y i a*X y a:=actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G y (conn y hΩ) R₁.1.1.1 (actual_registered_metric_symmetry gold U W R₀.gSymm t y) (pos y hΩ) i
    exact (actual_recovery_prescribed_physical_gauge_reads_the_mixed_native_rank_metric gold δ y dn (safe y hΩ).ne' i).trans (congrArg (fun k:ℝ=> -δ y*k) read)
  have point:=almost.self_of_nhds
  obtain ⟨_,_,bal⟩:=sc y hΩ
  have shift:=actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric (h y) (X y) (b y) (pos y hΩ) (bal.trans cz)
  obtain ⟨_,_,target,_,_,_,_,_⟩:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ A z σs es ei
  have nd:DifferentiableAt ℝ n y:=(((us _ target).contDiffAt (e.open_target.mem_nhds target)).differentiableAt (by simp)).comp y restActualGraphProjection.differentiableAt |>.exp
  have Diff:DifferentiableAt ℝ N y:=nd.congr_of_eventuallyEq germ₀
  have law:=actual_recovery_second_Maxwell_potential_itself_supplies_all_static_electric_gradient_rows Ω gold Er Φ Fold Cor R₀ w ws (fun a _=>wt a) wc y hΩ point.2.1 Diff real (conn y hΩ) (pos y hΩ) shift.1
  have pNy:p y=N y:=pN
  have actualLaw (i:Ix3):fderiv ℝ N y (eAxis i.succ)=p y* -(frameTwoEval (F₂ y) (restMassTrueGraphNormal G y).ofLp (frameUnit i.succ)):=by rw [pNy];exact law i
  obtain ⟨J,jg,jo,jn,out⟩:=actual_recovery_the_genuine_registered_zero_cost_and_scalar_static_branch_prove_the_original_native_section
    H D σ A u θ z σs es ei us Ω Er Φ Cor R₀ w ws (fun a _=>wt a) wc hΩ germ₀ hs (conn y hΩ) (pos y hΩ) gauge sg (p y) β (b y) d₀ sign point.2.2.1 βn d0 point.2.2.2.1 cz bal phase pot
      actualLaw
  obtain ⟨K,price,field⟩:=book y hΩ J jg jo jn
  obtain ⟨slot,zero,e1,b1,b2⟩:=actual_recovery_zero_measured_static_cost_erases_all_three_true_normal_Maxwell_slots
    G F₁ F₂ y J sg (N y) point.2.1 K (actualRecoveryNativeCurvatureInTrueFrame (Ω₀ y) J) field price
  exact out slot zero e1 b1 b2

#print axioms actual_recovery_the_one_original_physical_book_forces_every_native_positive_static_metric_and_field_slot
end
end EMClassification.Tod3.Recovery