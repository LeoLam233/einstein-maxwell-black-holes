import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_PHYSICAL_NULL_SCREEN_AND_ITS_INCOMING_GENERATOR_ARE_JOINTLY_ADMITTED_IN_EVERY_PRESCRIBED_SMALL_AFFINE_LAUNCH_ROOM_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_VISIBLE_HORIZON_EVENT_ACTUALLY_PRODUCES_COMPLETE_RADIAL_SCREEN_TRANSPORT_WITH_ITS_TWO_REQUIRED_JACOBI_CURVATURE_LAWS_R5
import TOD6_OTHER_END_ACTUAL_REAL_PHYSICAL_SCALING_OF_THE_ORIGINAL_SCREEN_VELOCITY_COMMUTES_WITH_AFFINE_NORMALIZATION_AND_PRESERVES_THE_INITIAL_GENERATOR_R2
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
/-- One physical reading of an entire true flight with the *given*
launch (base, direction, generator). The null line and curvature
information use that very same chart and transport, not an abstract
unmarked leaf. -/
def ClassificationInput.ActualHorizonGraphBox.ReadsOriginalPhysicalRadialFlight
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (b:M) (v k:TVec b) : Prop :=
  let e:=extChartAt STModel p
  let o:=e p
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let O:=(fun w:SpaceTimeModel => o+D.L w) ⁻¹' e.target
  let m:=chartGradient G (horizonActualGraphDefining D.b)
  let j:=fun r:ℝ => H.actualExpBase (b,r • v)
  let K:=fun r:ℝ => (H.generatorActualTransportEnd ((b,r • v),k)).2
  ∃ c:ℝ→GeodesicState,∃ Z:ℝ→SpaceTimeModel,
    TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c Z ∧
    (∀ r∈Icc (0:ℝ) 1,(c r).1=D.L.symm (e (j r)-o) ∧ Z r=D.L.symm (chartForward p (j r) (K r))) ∧
    ∀ r∈Icc (0:ℝ) 1,
      (c r).1=X (nullAreaGraphProjection (c r).1) ∧ (∃ α:ℝ,Z r=α • m (c r).1) ∧
      ∀ w,chartB G (c r).1 (m (c r).1) w=0 →
        chartB G (c r).1 (Z r) w=0 ∧ (∃ d:ℝ,-chartR G (c r).1 (Z r) w w=d • Z r) ∧
        ∀ α β:ℝ,chartR G (c r).1 w (α • Z r) (β • Z r)=0

theorem ClassificationInput.other_end_actual_one_original_affine_room_reads_all_nearby_incoming_frame_radial_flights_and_their_native_curvature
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
      D.OriginalSmoothPhysicalHorizon ∧ D.OriginalRadialGeneratorChartLaws ∧
      ∀ᶠ z:(ℝ×ℝ)×P in 𝓝 ((0:ℝ×ℝ),x),
        D.ReadsOriginalPhysicalRadialFlight (b z.2) (z.1.1 • U z.2+z.1.2 • W z.2) (k z.2) := by
  let p:=b x
  let e:=extChartAt STModel p
  let o:=e p
  obtain ⟨V,hV,hp,⟨D⟩,hZero⟩ := H.original_future_horizon_box_and_zero (hH x).1 (hH x).2
  have hD := D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
  have hRad := D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero
  have hGeometry := D.other_end_actual_own_zero_area_room_constructs_the_complete_native_radial_screen_geometry hZero
  obtain ⟨S₀,_,h₀,hS⟩ := hGeometry
  obtain ⟨B,hB,hB₀,hFlight⟩ := hS 0 h₀
  have hAdm := H.other_end_actual_whole_original_augmented_screen_frame_enters_every_true_graph_launch_room
    b hb k U W hH hSlots hRead γ hγ x D hD B hB hB₀
  refine ⟨V,hV,hp,D,hD,hRad,?_⟩
  filter_upwards [hAdm] with z hz
  obtain ⟨q,hq,μ,_,ha⟩ := hz
  obtain ⟨c,hc₀,hc,hGraph,hTrans⟩ := hFlight q hq
  obtain ⟨Z,hZ₀,hZ,_,_,_,hCurv⟩ := hTrans μ
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let m:=chartGradient G (horizonActualGraphDefining D.b)
  let v:=z.1.1 • U z.2+z.1.2 • W z.2
  have hLaunch : generatorTransportOut p (horizonActualAffinePhase o D.L (c 0),D.L (Z 0))=((b z.2,v),k z.2) := by
    change Z 0=μ • m (c 0).1 at hZ₀
    rw [hZ₀,hc₀]
    exact ha
  have hExact:=H.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
    p o D.L (b z.2) v (k z.2) c Z hc hZ hLaunch
  exact ⟨c,Z,hc,hZ,hExact,fun r hr => ⟨(hGraph r hr).2,(hCurv r hr).1,(hCurv r hr).2⟩⟩

/-- On a compact index set the geometry above holds on a single open
disk, still with the actual physical field and the whole closed ray.
The finite-cover chart need not have its own centre at the input y. -/
theorem ClassificationInput.other_end_actual_a_single_positive_radius_covers_every_genuine_native_closed_radial_flight_of_a_compact_frame_set
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P] [CompactSpace P]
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
    :
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ y:P,∃ x:P,∃ V:Set M,IsOpen V ∧ b x∈V ∧
      ∃ D:H.ActualHorizonGraphBox (b x) V,D.OriginalSmoothPhysicalHorizon ∧
        D.ReadsOriginalPhysicalRadialFlight (b y) (a.1 • U y+a.2 • W y) (k y) := by
  let Z:Set ((ℝ×ℝ)×P):={z|∃ x:P,∃ V:Set M,IsOpen V ∧ b x∈V ∧ ∃ D:H.ActualHorizonGraphBox (b x) V,
    D.OriginalSmoothPhysicalHorizon ∧ D.ReadsOriginalPhysicalRadialFlight (b z.2) (z.1.1 • U z.2+z.1.2 • W z.2) (k z.2)}
  have h (x:P) : ((0:ℝ×ℝ),x)∈interior Z := by
    obtain ⟨V,hV,hx,D,hD,_,hNear⟩ := H.other_end_actual_one_original_affine_room_reads_all_nearby_incoming_frame_radial_flights_and_their_native_curvature
      b hb k U W hH hSlots hRead γ hγ x
    exact mem_interior_iff_mem_nhds.mpr (hNear.mono (fun _ hf => ⟨x,V,hV,hx,D,hD,hf⟩))
  obtain ⟨ε,hε,hW⟩ := horizon_generator_compact_frame_common_open_radius (interior Z) isOpen_interior h
  have hInc : interior Z ⊆ Z := interior_subset
  exact ⟨ε,hε,fun a ha y => hInc (hW a ha y)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_original_affine_room_reads_all_nearby_incoming_frame_radial_flights_and_their_native_curvature
#print axioms EMClassification.ClassificationInput.other_end_actual_a_single_positive_radius_covers_every_genuine_native_closed_radial_flight_of_a_compact_frame_set
