import integration_tod3.RecoveryActualTheOriginalPositiveStaticWindowObtainsItsOwnWrittenHarmonicPotentialFromThePhysicalSpinCost

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse MPCenters
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualRecoveryOnePhysicalOriginalStaticWindowAt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (q:OrbitSpace H.flow H.outside) (z:H.actualOutsideOpen) : Prop :=
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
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
      (sg=1 ∨ sg= -1) ∧ 0≤β ∧ d₀=0 ∧ 1-β^2-d₀^2=0 ∧ Φ y=β*U y ∧ N=ᶠ[𝓝 y] n ∧ (h=ᶠ[𝓝 y] fun v=>A.metric q (restActualGraphProjection v)) ∧
      (∀a∈Ω,∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h a) v) ∧
      (∀a∈Ω,0<p a ∧ (p a)^2-(N a)^2=d₀^2 ∧ spinPhysicalQuadratic (h a) (X a).ofLp+(b a)^2=1-β^2-d₀^2) ∧
      ∀a∈Ω,ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook G F₁ F₂ Ω₀ sg a


theorem actual_recovery_the_true_product_native_chart_has_exactly_the_original_marked_orbit_point_and_section_time
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (q:OrbitSpace H.flow H.outside) (z:H.actualOutsideOpen) :
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W (A.chart q) D.a⁻¹) z.val=
      restTimeWrittenSlice (actualRecoveryOriginalSectionClock H D σ z.val) (A.chart q (H.actualOrbitProjection z)) := by
  intro W
  rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z]
  exact (actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart H D σ A q z).2.trans
    (congrArg _ (actual_recovery_extended_DOC_read_on_its_physical_source H 0 (fun v=>A.chart q (H.actualOrbitProjection v)) z))

theorem actual_recovery_an_original_native_window_at_its_base_has_the_one_point_genuine_spin_book
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen)
    (window:ActualRecoveryOnePhysicalOriginalStaticWindowAt H D σ A u θ (H.actualOrbitProjection z) z) :
    ActualRecoveryOnePhysicalOriginalStaticNode H D σ A u θ z := by
  obtain ⟨Ω,Er,Φ,B,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,gr,pos,sc,book⟩:=window
  refine ⟨Ω,Er,Φ,B,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,?_,pos,sc,book⟩
  have v:=gr.self_of_nhds
  apply v.trans
  apply congrArg (A.metric (H.actualOrbitProjection z))
  rw [actual_recovery_the_true_product_native_chart_has_exactly_the_original_marked_orbit_point_and_section_time H D σ A _ z,rest_actual_graph_projection_slice]

theorem actual_recovery_the_same_registered_original_windows_have_intrinsically_harmonic_log_lapse_on_every_native_spatial_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ)
    (us:∀q,ContDiffOn ℝ ∞ (u ∘ (A.chart q).symm) (A.chart q).target)
    (windows:∀q z,H.actualOrbitProjection z∈(A.chart q).source→ActualRecoveryOnePhysicalOriginalStaticWindowAt H D σ A u θ q z)
    (q:OrbitSpace H.flow H.outside) (x:SpaceModel) (hx:x∈(A.chart q).target) :
    actualRecoveryDensityLaplace (A.metric q) (u ∘ (A.chart q).symm) x=0 := by
  let e:=A.chart q
  let z:=σ (e.symm x)
  have orbit:H.actualOrbitProjection z=e.symm x:=sect _
  have src:H.actualOrbitProjection z∈e.source:=orbit.symm ▸ e.map_target hx
  obtain ⟨Ω,Er,Φ,B,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,gr,pos,sc,book⟩:=windows q z src
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let y:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹) z.val
  let clock:=actualRecoveryOriginalSectionClock H D σ z.val
  have same:y=restTimeWrittenSlice clock x:=by
    have E:=actual_recovery_the_true_product_native_chart_has_exactly_the_original_marked_orbit_point_and_section_time H D σ A q z
    change y=restTimeWrittenSlice clock (e (H.actualOrbitProjection z)) at E
    rwa [orbit,e.right_inv hx] at E
  have good:∀ᶠ b in 𝓝 x,DifferentiableAt ℝ (u ∘ e.symm) b ∧ 0<(A.metric q b).det:=
    (e.open_target.eventually_mem hx).mono (fun b hb=>⟨((us q b hb).contDiffAt (e.open_target.mem_nhds hb)).differentiableAt (by simp),A.metricPositive q b hb⟩)
  have hΩ:restTimeWrittenSlice clock x∈Ω:=same ▸ hy
  refine actual_recovery_the_original_positive_static_chart_already_contains_the_harmonic_equation_of_its_own_spatial_potential Ω _ Er Φ _ B R safe sg sign _ _ clock x hΩ good pos ?_ book ?_ ?_
  · intro v hv
    obtain ⟨a,b,c⟩:=sc v hv
    exact ⟨a,by rw [d0] at b;linarith,c.trans cz⟩
  · exact same ▸ germ
  · exact same ▸ gr

#print axioms actual_recovery_the_true_product_native_chart_has_exactly_the_original_marked_orbit_point_and_section_time
#print axioms actual_recovery_an_original_native_window_at_its_base_has_the_one_point_genuine_spin_book
#print axioms actual_recovery_the_same_registered_original_windows_have_intrinsically_harmonic_log_lapse_on_every_native_spatial_chart
end
end EMClassification.Tod3.Recovery