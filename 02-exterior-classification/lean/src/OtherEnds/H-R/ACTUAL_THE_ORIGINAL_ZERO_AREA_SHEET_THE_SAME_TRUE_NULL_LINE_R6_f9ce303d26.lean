import TOD6_OTHER_END_ACTUAL_A_WRITTEN_RECURRENT_GRAPH_TRANSPORTS_EVERY_NATIVE_RADIAL_NULL_LINE_BEFORE_THE_LARGE_ORIGINAL_HORIZON_CHART_IS_SUBSTITUTED
import TOD6_OTHER_END_ACTUAL_THE_AFFINE_RADICAL_EIGENLAW_AND_ITS_TRANSPORTED_MULTIPLE_FOLLOW_POINTWISE_FROM_RECURRENT_NULLITY_ON_THE_VERY_SAME_CLOSED_RADIAL_CURVE
import TOD6_OTHER_END_ACTUAL_THE_SAME_GENUINE_ORDINARY_HORIZON_ROOM_PAYS_RADICAL_RECURRENCE_AND_RADIAL_JACOBI_CURVATURE_FOR_THE_ACTUAL_METRIC_R3
import TOD6_OTHER_END_ACTUAL_IN_A_TRUE_LORENTZ_SCREEN_EVERY_NULL_ORTHOGONAL_VECTOR_IS_THE_SAME_RADICAL_LINE_AND_ITS_CURVATURE_COEFFICIENT_TRANSFERS_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_GEODESIC_CONTAINED_IN_THE_REAL_GRAPH_HAS_ITS_NATIVE_VELOCITY_AND_NORMAL_RECURRENCE_AT_BOTH_CLOSED_ENDPOINTS_R3
import TOD6_OTHER_END_ACTUAL_THE_PARALLEL_TRANSPORT_OF_A_NULL_GENERATOR_ANNIHILATES_EVERY_TRUE_SCREEN_TANGENT_ALONG_THE_SAME_SHORT_HORIZON_GEODESIC
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- Derive the normal and the eigenline for radial Jacobi from one
actual zero-area horizon room. The only arc data here are the true
geodesic and its parallel transport, and containment of its actual
position in this one sheet. There is no entered normal recurrence,
entered tangency, entered curvature invariance, or chosen dual. -/
theorem other_end_actual_radial_parallel_transport_on_the_same_original_graph_inherits_its_full_curvature_eigenline
    (D:H.ActualHorizonGraphBox p V) (hD:D.OriginalRadialGeneratorChartLaws) :
    ∃ r>0, let z := extChartAt STModel p p
      let O := {w:SpaceTimeModel | z+D.L w∈(extChartAt STModel p).target}
      let X := fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
      let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
      let k := chartGradient G (horizonActualGraphDefining D.b)
      let P := nullAreaGraphProjection
      ∀ c:ℝ→GeodesicState,∀ K:ℝ→SpaceTimeModel,
        TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c K →
        (∀ t∈Icc (0:ℝ) 1, P (c t).1∈ball 0 r ∧ (c t).1=X (P (c t).1)) →
        (∃ a:ℝ,K 0=a • k (c 0).1) →
        ∀ t∈Icc (0:ℝ) 1,
          (∃ a:ℝ,K t=a • k (c t).1) ∧
          (∀ v,chartB G (c t).1 (k (c t).1) v=0 → chartB G (c t).1 (K t) v=0) ∧
          ∀ v,chartB G (c t).1 (k (c t).1) v=0 →
            ∃ d:ℝ, -chartR G (c t).1 (k (c t).1) v v=d • k (c t).1 ∧
              -chartR G (c t).1 (K t) v v=d • K t := by
  let e := extChartAt STModel p
  let z := e p
  let O := {w:SpaceTimeModel | z+D.L w∈e.target}
  let X := fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let k := chartGradient G (horizonActualGraphDefining D.b)
  let P := nullAreaGraphProjection
  let η := horizonGeneratorPulledEta G X k (eAxis 0)
  have h : ∃ r>0,otherEndNativeRadialGraphLaws G X k η r := hD
  obtain ⟨r,hr,hLaw⟩:=h
  change ∃ r>0,otherEndNativeRadialLineLaw G O X P k r
  have hG : RegularWrittenMetric G O := by
    intro w hw
    have hm := H.actual_horizon_affine_connection_and_jet p z D.L hw
    exact ⟨hm.2,(nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p hw)).ne,hm.1.symm⟩
  have hS := nullArea_affineMetric_symm (coordTensor H.g p) z D.L (coordTensor_symm H.g H.lorentz p)
  refine ⟨r,hr,other_end_actual_native_radial_graph_transports_the_true_generator_and_both_tangent_curvature_readings G O X P k η r hLaw hG hS ?_⟩
  intro w hw Z
  obtain ⟨E,hE⟩:=horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z w D.L hw
  exact horizon_lightScreen_from_written_Lorentz_frame _ E hE Z

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_radial_parallel_transport_on_the_same_original_graph_inherits_its_full_curvature_eigenline
