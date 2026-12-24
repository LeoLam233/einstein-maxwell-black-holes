import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SINGLE_PHYSICAL_SECTION_HAS_THE_SAME_TRUE_LAPSE_AND_SCALAR_LOG_IN_EACH_GENUINE_SPACETIME_ADAPTED_ROOM_BEFORE_CHOOSING_THE_MODEL_M64
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACELIKE_SECTION_GIVES_SMOOTH_LAPSE_AND_BOTH_TRUE_ERNST_SCALARS_AND_THE_GENUINE_RAISED_SHIFT_BEFORE_CARTAN_M43

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic PairedGeometry SpinClifford SpatialChartCovariance StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {B M:Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_chartwise_reading_of_the_original_section_and_four_tensor_determines_the_full_germ_of_the_global_axial_scalar_in_an_actual_shifted_Gauss_chart
    (A:ActualSpatialMetricAtlas B) (σ:B→M) (G:MetricField M) (T:(x:M)→TVec x) (p:M→ℝ)
    (smooth:∀q y,y∈(A.chart q).target→MDifferentiableAt CutModel STModel (σ∘(A.chart q).symm) y)
    (q:B) (V:Set SpaceModel) (vo:IsOpen V) (inc:V⊆(A.chart q).target)
    (κ:SpaceTimeModel→M) (t:ℝ) (g:Cov2) (p₀:SpaceTimeModel→ℝ):
    let S:=restTimeWrittenSlice t
    let D:=fun z=>mfderiv STModel STModel κ (S z)
    let n:=fun z=>restMassTrueGraphLapse g (S z)
    let ℓ:=fun z=>Real.log (p₀ (S z)+n z)
    let X:=fun z=>(actualRecoveryTrueProductShift g (S z)).ofLp
    let u:=fun o=>Real.log (p (σ o)+knActualIntrinsicGraphLapse A σ G T o)
    let ξ:=knActualOriginalSectionCovector A σ (fun x=>G x (T x))
    EqOn (σ∘(A.chart q).symm) (κ∘S) V →
    (∀z∈V,MDifferentiableAt STModel STModel κ (S z) ∧ T (κ (S z))=D z (eAxis 0)) →
    (∀z∈V,∀i j,g (S z) i j=G (κ (S z)) (D z (eAxis i)) (D z (eAxis j))) →
    (∀z∈V,A.metric q z=knActualOriginalSectionIntrinsicMetric A σ G q z ∧ p (κ (S z))=p₀ (S z)) →
    (∀z∈V,MetricConnectionAt g (S z) ∧ (g (S z)).det<0 ∧ (g (S z)).transpose=g (S z) ∧
      ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q z) v) →
    (∀z∈V,DifferentiableAt ℝ ℓ z) →
    ∀z∈V,(u∘(A.chart q).symm)=ᶠ[𝓝 z]ℓ ∧
      (actualRecoveryAtlasAxialScalar A u ξ ∘ (A.chart q).symm)=ᶠ[𝓝 z]actualRecoveryAxialElectricRead ℓ X:=by
  intro S D n ℓ X u ξ geom kd slots src regular du
  let e:=A.chart q
  have zd (z:SpaceModel) (hz:z∈V):(σ∘e.symm)=ᶠ[𝓝 z](κ∘S):=(vo.eventually_mem hz).mono (fun _ hy=>geom hy)
  have ul (z:SpaceModel) (hz:z∈V):u (e.symm z)=ℓ z:=by
    let o:=e.symm z
    have hq:o∈e.source:=e.map_target (inc hz)
    have eq:e o=z:=e.right_inv (inc hz)
    have cc:=kn_actual_one_original_spacetime_graph_and_its_stationary_curvature_calibrate_the_native_lapse_and_log_of_the_same_potential_on_every_adapted_chart A σ G T p smooth o q hq κ t g
    change ((σ∘e.symm)=ᶠ[𝓝 (e o)](κ∘S)) → _ at cc
    rw [eq] at cc
    obtain ⟨conn,lor,sy,pos⟩:=regular z hz
    have v:Real.log (p (σ o)+knActualIntrinsicGraphLapse A σ G T o)=Real.log (p (κ (S z))+n z):=
      (cc (zd z hz) (kd z hz).1 (kd z hz).2 (slots z hz) (src z hz).1 conn lor sy pos).2
    rw [(src z hz).2] at v
    exact v
  have ug (z:SpaceModel) (hz:z∈V):u∘e.symm=ᶠ[𝓝 z]ℓ:=(vo.eventually_mem hz).mono (fun y hy=>ul y hy)
  have cv:=kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom A σ (fun x=>G x (T x)) smooth
  intro z hz
  refine ⟨ug z hz,?_⟩
  filter_upwards [vo.eventually_mem hz] with y hy
  let o:=e.symm y
  have oq:o∈e.source:=e.map_target (inc hy)
  have ey:e o=y:=e.right_inv (inc hy)
  obtain ⟨conn,lor,sy,pos⟩:=regular y hy
  obtain ⟨metric,mix⟩:=kn_actual_a_single_genuine_adapted_original_spacetime_chart_and_the_real_clock_generator_pay_all_six_spatial_and_all_three_mixed_atlas_slots A σ G T q y κ t g (zd y hy) (kd y hy).1 (kd y hy).2 (slots y hy)
  let h:=restMassPhysicalSpatialBlock g (S y)
  have hm:A.metric q y=h:=(src y hy).1.trans metric
  have ph:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v:=hm ▸ pos
  have hs:∀i j,h i j=h j i:=fun i j=>congrArg (fun m:FourMatrix=>m j.succ i.succ) sy
  have low:ξ q y=h.mulVec (X y):=mix.trans (funext (fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node g (S y) conn lor sy ph i))
  have ax:actualNativeRaiseCovector (A.metric q) (ξ q) y=X y:=by
    unfold actualNativeRaiseCovector
    rw [hm,low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h hs ph),Matrix.one_mulVec]
  have diff:DifferentiableAt ℝ (u∘e.symm) (e o):=ey.symm ▸ (du y hy).congr_of_eventuallyEq (ug y hy)
  have reg:=actual_recovery_original_axial_scalar_same_in_each_physical_chart A u ξ cv o q o (A.memSource o) oq diff
  change actualRecoveryAtlasAxialScalar A u ξ o=actualRecoveryAxialElectricRead (u∘e.symm) (actualNativeRaiseCovector (A.metric q) (ξ q)) (e o) at reg
  rw [ey] at reg
  have jet:actualRecoveryLogDifferentialAxis (u∘e.symm) y=actualRecoveryLogDifferentialAxis ℓ y:=
    funext (fun i=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (ug y hy).fderiv_eq)
  exact reg.trans (by unfold actualRecoveryAxialElectricRead;rw [jet,ax])

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_chartwise_reading_of_the_original_section_and_four_tensor_determines_the_full_germ_of_the_global_axial_scalar_in_an_actual_shifted_Gauss_chart
