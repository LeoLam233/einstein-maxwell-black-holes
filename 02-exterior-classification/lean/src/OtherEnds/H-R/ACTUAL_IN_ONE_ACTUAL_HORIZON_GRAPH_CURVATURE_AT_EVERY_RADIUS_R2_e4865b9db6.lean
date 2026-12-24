import TOD6_OTHER_END_ACTUAL_EVERY_CLOSED_RADIAL_ENDPOINT_OF_A_GENUINE_ADMITTED_NULL_SCREEN_FLIGHT_LIES_IN_THE_SAME_ACTUAL_CHART_SOURCE_AND_IS_ITS_OWN_PHYSICAL_INVERSE_CHART_POINT_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_ZERO_AREA_HORIZON_AND_FRAME_CLOCK_PRODUCE_A_COMMON_DISK_OF_GENUINE_PHYSICAL_LONGITUDINAL_DERIVATIVES_PARALLEL_TO_THE_OWN_RADIAL_GENERATOR_R7
import TOD6_OTHER_END_ACTUAL_REAL_PHYSICAL_SCALING_OF_THE_ORIGINAL_SCREEN_VELOCITY_COMMUTES_WITH_AFFINE_NORMALIZATION_AND_PRESERVES_THE_INITIAL_GENERATOR_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1750000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsClosedPhysicalRadialStripAt
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (b:M) (v k:TVec b) : Prop :=
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) o L
  let O:=(fun w:SpaceTimeModel => o+L w) ⁻¹' e.target
  let F:=fun r:ℝ => H.actualExpBase (b,r • v)
  let K:=fun r:ℝ => (H.generatorActualTransportEnd ((b,r • v),k)).2
  ∃ c:ℝ→GeodesicState,∃ Z:ℝ→SpaceTimeModel,TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c Z ∧
    ∀ r∈Icc (0:ℝ) 1,(c r).1=L.symm (e (F r)-o) ∧ Z r=L.symm (chartForward p (F r) (K r)) ∧ F r∈e.source ∧
      ∀ α β:ℝ,chartR G (c r).1 (c r).2 (α • Z r) (β • Z r)=0

variable [MeasurableSpace M] [BorelSpace M]

/-- The same physical graph room serves every sufficiently close launch,
and for each launch the entire closed segment including both endpoints.
No radial strip or vanishing mixed curvature is part of the premises. -/
theorem ClassificationInput.other_end_actual_original_horizon_frame_owns_a_whole_open_product_of_true_radial_strips_with_native_speed_curvature
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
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
    ∃ (V:Set M) (D:H.ActualHorizonGraphBox (b x) V) (ε:ℝ),0<ε ∧ ∃ T∈𝓝 x,
      ∀ a:ℝ×ℝ,‖a‖<ε → ∀ y∈T,H.OwnsClosedPhysicalRadialStripAt (b x) ((extChartAt STModel (b x)) (b x)) D.L
        (b y) (a.1 • U y+a.2 • W y) (k y) := by
  let p:=b x
  let e:=extChartAt STModel p
  let o:=e p
  obtain ⟨V,_,_,⟨D⟩,hZero⟩:=H.original_future_horizon_box_and_zero (hH x).1 (hH x).2
  have hSmooth:=D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
  have hTest:=D.own_original_zero_area_graph_constructs_the_native_radial_clock_family_with_its_actual_speed_tests hZero
  obtain ⟨S₀,_,hz,hLaunch⟩:=hTest
  obtain ⟨A,B,hB,hB₀,hArc⟩:=hLaunch 0 hz
  have hAdm:=H.other_end_actual_whole_original_augmented_screen_frame_enters_every_true_graph_launch_room
    b hb k U W hH hSlots hRead γ hγ x D hSmooth B hB hB₀
  let R:=fun z:(ℝ×ℝ)×P => H.OwnsClosedPhysicalRadialStripAt p o D.L (b z.2) (z.1.1 • U z.2+z.1.2 • W z.2) (k z.2)
  have hR:∀ᶠ t:(ℝ×ℝ)×P in 𝓝 (0,x),R t:=by
    filter_upwards [hAdm] with t ht
    let y:=t.2
    let a:=t.1
    let m:=chartGradient (nullFluxBoxMetric (coordTensor H.g p) o D.L) (horizonActualGraphDefining D.b)
    obtain ⟨q,hq,μ,hμ,hTrue⟩:=ht
    obtain ⟨_,c,h₀c,hc,hZ⟩:=hArc q hq
    obtain ⟨Z,hZ₀,hPT,_,_,hSpeed,_⟩:=hZ μ hμ
    have hInitial:generatorTransportOut p (horizonActualAffinePhase o D.L (c 0),D.L (Z 0))=((b y,a.1 • U y+a.2 • W y),k y):=by
      change Z 0=μ • m (c 0).1 at hZ₀
      rw [hZ₀,h₀c]
      exact hTrue
    have hR':=H.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
      p o D.L (b y) (a.1 • U y+a.2 • W y) (k y) c Z hc hPT hInitial
    have hSource:=H.other_end_actual_all_genuine_scaled_disk_endpoints_are_the_actual_inverse_chart_point_and_belong_to_the_same_physical_source
      p o D.L (b y) (a.1 • U y+a.2 • W y) (k y) c Z hc hPT hInitial
    exact ⟨c,Z,hc,hPT,fun r hr => ⟨(hR' r hr).1,(hR' r hr).2,(hSource r hr).2,(hSpeed r hr).2⟩⟩
  obtain ⟨S,hS,T,hT,hST⟩:=mem_nhds_prod_iff.mp hR
  obtain ⟨ε,hε,he⟩:=Metric.mem_nhds_iff.mp hS
  refine ⟨V,D,ε,hε,T,hT,?_⟩
  intro a ha y hy
  exact hST (show (a,y)∈S×ˢT from ⟨he (by simpa only [Metric.mem_ball,dist_zero_right] using ha),hy⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_horizon_frame_owns_a_whole_open_product_of_true_radial_strips_with_native_speed_curvature
