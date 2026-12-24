import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_AREA_SHEET_FORCES_THE_RADIAL_PARALLEL_GENERATOR_AND_ITS_JACOBI_CURVATURE_INTO_THE_SAME_TRUE_NULL_LINE_R6
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_FIRST_SCREEN_SOLVES_THE_FULL_PROJECTED_SPRAY_ON_ANY_PRESCRIBED_SUBROOM_WITH_ITS_AFFINE_GEODESIC_AND_ORIGINAL_RADIAL_TRANSPORT
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MAXWELL_ZERO_AREA_ROOM_KILLS_CURVATURE_IN_TWO_RADICAL_SLOTS_FOR_THE_ACTUAL_RADIAL_CLOCK_TRANSPORT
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
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- All radial seams refer to the same original curve, metric,
canonical K and chart. In particular the geometry below no longer takes
an ambient geodesic, a parallel field or a curvature model as an input. -/
def CompleteNativeRadialScreenGeometry (D:H.ActualHorizonGraphBox p V) : Prop :=
  let z:=extChartAt STModel p p
  let e:=extChartAt STModel p
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let O:=(fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  ∃ U:Set SpaceModel,IsOpen U ∧ (0:SpaceModel)∈U ∧ ∀ x∈U,
    ∃ W:Set (SpaceModel×SpaceModel),IsOpen W ∧ (x,0)∈W ∧ ∀ q∈W,
      ∃ c:ℝ→GeodesicState, c 0=(X q.1,fderiv ℝ X q.1 q.2) ∧
        TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧
        (∀ t∈Icc (0:ℝ) 1,nullAreaGraphProjection (c t).1∈U ∧
          (c t).1=X (nullAreaGraphProjection (c t).1)) ∧
        ∀ μ:ℝ, ∃ K:ℝ→SpaceTimeModel, K 0=μ • k (c 0).1 ∧ ParallelAlong G c K ∧
          let f:=fun t:ℝ => (horizonActualAffinePhase z D.L (c t),D.L (K t))
          (∀ t∈Icc (0:ℝ) 1,H.GeneratorTransportAt (generatorTransportOut p ∘ f) t) ∧
          (∀ t∈Icc (0:ℝ) 1,
            H.generatorActualTransportEnd (generatorTransportOut p (generatorTransportScale t (f 0))) =
              generatorTransportOut p (generatorTransportScale t (f t))) ∧
          H.actualExpPhase (generatorTransportOut p (f 0)).1=(generatorTransportOut p (f 1)).1 ∧
          ∀ t∈Icc (0:ℝ) 1,(∃ a:ℝ,K t=a • k (c t).1) ∧
            ∀ v,chartB G (c t).1 (k (c t).1) v=0 →
              chartB G (c t).1 (K t) v=0 ∧ (∃ d:ℝ,-chartR G (c t).1 (K t) v v=d • K t) ∧
              ∀ α β:ℝ,chartR G (c t).1 v (α • K t) (β • K t)=0

theorem other_end_actual_own_zero_area_room_constructs_the_complete_native_radial_screen_geometry
    (D:H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ:M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ⊆V → H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    D.CompleteNativeRadialScreenGeometry := by
  have hD := D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
  have hR := D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero
  obtain ⟨r,hr,hR⟩ := D.other_end_actual_radial_parallel_transport_on_the_same_original_graph_inherits_its_full_curvature_eigenline hR
  obtain ⟨r',hr',hZ⟩ := D.other_end_actual_original_maxwell_zero_area_room_kills_the_two_radical_curvature_slots hZero
  let z:=extChartAt STModel p p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  obtain ⟨U,hU,h0,hUr,hW⟩ := D.other_end_actual_every_small_original_intrinsic_launch_keeps_all_times_and_genuine_transport_in_any_prescribed_graph_subroom hD
    (min r r') (lt_min hr hr')
  refine ⟨U,hU,h0,?_⟩
  intro x hx
  obtain ⟨W,hWo,hxW,hC⟩ := hW x hx
  refine ⟨W,hWo,hxW,?_⟩
  intro q hq
  obtain ⟨c,hc0,hc,hg,hK⟩ := hC q hq
  refine ⟨c,hc0,hc,hg,?_⟩
  intro μ
  obtain ⟨K,hK0,hPT,hphys⟩ := hK (μ • k (c 0).1)
  refine ⟨K,hK0,hPT,hphys.1,hphys.2.1,hphys.2.2,?_⟩
  have hR' := hR c K hc hPT (fun t ht => ⟨ball_subset_ball (min_le_left _ _) (hUr (hg t ht).1),(hg t ht).2⟩) ⟨μ,hK0⟩
  intro t ht
  obtain ⟨hLine,hTan,hEig⟩ := hR' t ht
  refine ⟨hLine,?_⟩
  intro v hv
  obtain ⟨d,_,hd⟩ := hEig v hv
  refine ⟨hTan v hv,⟨d,hd⟩,?_⟩
  intro α β
  obtain ⟨a,ha⟩ := hLine
  have hWeak : chartR G (c t).1 v ((α*a) • k (c t).1) ((β*a) • k (c t).1)=0 := by
    rw [(hg t ht).2] at hv ⊢
    exact hZ _ (ball_subset_ball (min_le_right _ _) (hUr (hg t ht).1)) v hv _ _
  rw [ha,smul_smul,smul_smul]
  exact hWeak

end ClassificationInput.ActualHorizonGraphBox

theorem ClassificationInput.other_end_actual_visible_horizon_produces_radial_flights_the_actual_parallel_generator_and_both_jacobi_curvature_laws
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hI:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,
      D.OriginalSmoothPhysicalHorizon ∧ D.CompleteNativeRadialScreenGeometry := by
  obtain ⟨V,hV,hpV,⟨D⟩,hZero⟩ := H.original_future_horizon_box_and_zero hp hI
  exact ⟨V,hV,hpV,D,D.original_horizon_physical_rigidity_of_its_own_zero_box hZero,
    D.other_end_actual_own_zero_area_room_constructs_the_complete_native_radial_screen_geometry hZero⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_own_zero_area_room_constructs_the_complete_native_radial_screen_geometry
#print axioms EMClassification.ClassificationInput.other_end_actual_visible_horizon_produces_radial_flights_the_actual_parallel_generator_and_both_jacobi_curvature_laws
