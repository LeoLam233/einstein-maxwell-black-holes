import TOD6_OTHER_END_ACTUAL_EVERY_CLOSED_RADIAL_ENDPOINT_OF_A_GENUINE_ADMITTED_NULL_SCREEN_FLIGHT_LIES_IN_THE_SAME_ACTUAL_CHART_SOURCE_AND_IS_ITS_OWN_PHYSICAL_INVERSE_CHART_POINT_R3
import TOD6_OTHER_END_ACTUAL_ONE_RETAINED_ORIGINAL_HORIZON_BOX_READS_THE_ACTUAL_EXPONENTIAL_AND_NATIVE_PARALLEL_GENERATOR_AT_EVERY_RADIUS_OF_ALL_NEARBY_PHYSICAL_FRAME_DISKS_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
/-- All quantities here are read from the point of the actual exponential.
The explicit source clause matters because chart functions are totalized. -/
def ClassificationInput.ActualHorizonGraphBox.PaysPhysicalEndpointTangent
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (b:M) (v k:TVec b) : Prop :=
  let e:=extChartAt STModel p
  let o:=e p
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let m:=chartGradient G (horizonActualGraphDefining D.b)
  let q:=H.actualExpBase (b,v)
  let j:=D.L.symm (e q-o)
  let K:=(H.generatorActualTransportEnd ((b,v),k)).2
  q∈e.source ∧ j=X (nullAreaGraphProjection j) ∧
    ContDiffAt ℝ (1+1) X (nullAreaGraphProjection j) ∧
    (∃ α:ℝ,D.L.symm (chartForward p q K)=α • m j) ∧
    ∀ w:SpaceTimeModel,chartB G j (m j) w=0 ↔ ∃ u,fderiv ℝ X (nullAreaGraphProjection j) u=w

theorem ClassificationInput.other_end_actual_same_original_horizon_room_records_all_true_screen_endpoint_tangent_spaces_and_physical_line_readings
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P]
    (b:P→M) (hb:Continuous b) (k U W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0)
    (x:P) :
    ∃ V:Set M,IsOpen V ∧ b x∈V ∧ ∃ D:H.ActualHorizonGraphBox (b x) V,
      D.OriginalSmoothPhysicalHorizon ∧ ∀ᶠ z:(ℝ×ℝ)×P in 𝓝 ((0:ℝ×ℝ),x),
        D.PaysPhysicalEndpointTangent (b z.2) (z.1.1 • U z.2+z.1.2 • W z.2) (k z.2) := by
  let p:=b x
  let e:=extChartAt STModel p
  let o:=e p
  obtain ⟨V,hV,hp,⟨D⟩,hZero⟩:=H.original_future_horizon_box_and_zero (hH x).1 (hH x).2
  have hD:=D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
  have hS:=D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero
  obtain ⟨r,hr,hR⟩:=D.other_end_actual_radial_parallel_transport_on_the_same_original_graph_inherits_its_full_curvature_eigenline hS
  obtain ⟨δ,hδ,hG⟩:=hS
  obtain ⟨S₀,_,h₀,hSmall,hAll⟩:=D.other_end_actual_every_small_original_intrinsic_launch_keeps_all_times_and_genuine_transport_in_any_prescribed_graph_subroom
    hD (min r δ) (lt_min hr hδ)
  obtain ⟨B,hBo,hB₀,hFlight⟩:=hAll 0 h₀
  have hAdm:=H.other_end_actual_whole_original_augmented_screen_frame_enters_every_true_graph_launch_room
    b hb k U W hH hSlots hRead γ hγ x D hD B hBo hB₀
  refine ⟨V,hV,hp,D,hD,?_⟩
  filter_upwards [hAdm] with z hz
  obtain ⟨u,hu,μ,_,hLaunch⟩:=hz
  obtain ⟨c,hc₀,hc,hGraph,hTrans⟩:=hFlight u hu
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let m:=chartGradient G (horizonActualGraphDefining D.b)
  let P₀:=nullAreaGraphProjection
  let v:=z.1.1 • U z.2+z.1.2 • W z.2
  let q:=H.actualExpBase (b z.2,v)
  let j:=D.L.symm (e q-o)
  let K:=(H.generatorActualTransportEnd ((b z.2,v),k z.2)).2
  obtain ⟨Z,hZ₀,hZ,_⟩:=hTrans (μ • m (c 0).1)
  have hInit : generatorTransportOut p (horizonActualAffinePhase o D.L (c 0),D.L (Z 0))=((b z.2,v),k z.2) := by
    rw [hZ₀,hc₀]
    exact hLaunch
  have hJ:=H.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
    p o D.L (b z.2) v (k z.2) c Z hc hZ hInit
  have hSrc:=H.other_end_actual_all_genuine_scaled_disk_endpoints_are_the_actual_inverse_chart_point_and_belong_to_the_same_physical_source
    p o D.L (b z.2) v (k z.2) c Z hc hZ hInit
  have hi : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hq : q∈e.source := by simpa only [one_smul] using (hSrc 1 hi).2
  have hj : (c 1).1=j := by simpa only [one_smul] using (hJ 1 hi).1
  have hV' : Z 1=D.L.symm (chartForward p q K) := by
    have hEq:=congrArg (fun w:TVec (b z.2) => D.L.symm (chartForward p (H.actualExpBase (b z.2,w))
      (H.generatorActualTransportEnd ((b z.2,w),k z.2)).2)) (one_smul ℝ v)
    exact ((hJ 1 hi).2).trans hEq
  have hg : (c 1).1=X (P₀ (c 1).1) := (hGraph 1 hi).2
  have hS₁:=hG (P₀ (c 1).1) (ball_subset_ball (min_le_right r δ) (hSmall (hGraph 1 hi).1))
  have hk' := (hR c Z hc hZ
    (fun t ht => ⟨ball_subset_ball (min_le_left r δ) (hSmall (hGraph t ht).1),(hGraph t ht).2⟩)
    ⟨μ,hZ₀⟩ 1 hi).1
  change q∈e.source ∧ j=X (P₀ j) ∧ ContDiffAt ℝ (1+1) X (P₀ j) ∧
    (∃ a:ℝ,D.L.symm (chartForward p q K)=a • m j) ∧
    ∀ w:SpaceTimeModel,chartB G j (m j) w=0 ↔ ∃ u,fderiv ℝ X (P₀ j) u=w
  rw [←hj,←hV']
  refine ⟨hq,hg,hS₁.1,hk',?_⟩
  intro w
  have ht:=hS₁.2.2.2.2.2.2.1 w
  change chartB G (X (P₀ (c 1).1)) (m (X (P₀ (c 1).1))) w=0 ↔ ∃ u,fderiv ℝ X (P₀ (c 1).1) u=w at ht
  rw [←hg] at ht
  exact ht

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_original_horizon_room_records_all_true_screen_endpoint_tangent_spaces_and_physical_line_readings
