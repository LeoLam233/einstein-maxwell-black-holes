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
/-- Isolate typed slots *before* substituting a large actual horizon
box. These fields are precisely the existing original graph laws. -/
def otherEndNativeRadialGraphLaws (G:Cov2) (X:SpaceModel→SpaceTimeModel) (k:SpaceTimeModel→SpaceTimeModel)
    (η:SpaceModel→SpaceModel→L[ℝ]ℝ) (r:ℝ) : Prop :=
  ∀ x∈ball (0:SpaceModel) r,
    ContDiffAt ℝ (1+1) X x ∧ ContDiffAt ℝ (1+1) k (X x) ∧
    DifferentiableAt ℝ η x ∧ chartB G (X x) (k (X x)) (k (X x))=0 ∧
    chartB G (X x) (k (X x)) (eAxis 0)=1 ∧
    (∀ a:SpaceModel, normCutPullNabla G X (k ∘ X) x a=η x a • k (X x)) ∧
    (∀ w:SpaceTimeModel, chartB G (X x) (k (X x)) w=0 ↔ ∃ a, fderiv ℝ X x a=w) ∧
    ∀ w:SpaceTimeModel, chartB G (X x) (k (X x)) w=0 →
      ∃ d:ℝ, -chartR G (X x) (k (X x)) w w=d • k (X x)

def otherEndNativeRadialLineLaw (G:Cov2) (O:Set SpaceTimeModel) (X:SpaceModel→SpaceTimeModel)
    (P:SpaceTimeModel→L[ℝ]SpaceModel) (k:SpaceTimeModel→SpaceTimeModel) (r:ℝ) : Prop :=
  ∀ c:ℝ→GeodesicState,∀ K:ℝ→SpaceTimeModel,
    TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c K →
    (∀ t∈Icc (0:ℝ) 1,P (c t).1∈ball 0 r ∧ (c t).1=X (P (c t).1)) →
    (∃ a:ℝ,K 0=a • k (c 0).1) →
    ∀ t∈Icc (0:ℝ) 1,(∃ a:ℝ,K t=a • k (c t).1) ∧
      (∀ v,chartB G (c t).1 (k (c t).1) v=0 → chartB G (c t).1 (K t) v=0) ∧
      ∀ v,chartB G (c t).1 (k (c t).1) v=0 → ∃ d:ℝ,-chartR G (c t).1 (k (c t).1) v v=d • k (c t).1 ∧
        -chartR G (c t).1 (K t) v v=d • K t

theorem other_end_actual_native_radial_graph_transports_the_true_generator_and_both_tangent_curvature_readings
    (G:Cov2) (O:Set SpaceTimeModel) (X:SpaceModel→SpaceTimeModel)
    (P:SpaceTimeModel→L[ℝ]SpaceModel) (k:SpaceTimeModel→SpaceTimeModel) (η:SpaceModel→SpaceModel→L[ℝ]ℝ)
    (r:ℝ) (hLaw:otherEndNativeRadialGraphLaws G X k η r)
    (hG:RegularWrittenMetric G O) (hS:∀ x i j,G x i j=G x j i)
    (hFrame:∀ x∈O,∀ Z:SpaceTimeModel,∃ U V,LightScreen (chartB G x) Z U V) :
    otherEndNativeRadialLineLaw G O X P k r := by
  have hRpoint (u:SpaceModel) (hu:u∈ball (0:SpaceModel) r) :
      ∀ w,chartB G (X u) (k (X u)) w=0 → ∃ d:ℝ,-chartR G (X u) (k (X u)) w w=d • k (X u) := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := hLaw u hu
    exact h
  intro c K hc hK hGraph hInit
  let y := fun t:ℝ => P (c t).1
  let L := fun t:ℝ => k (c t).1
  let b := fun t:ℝ => η (y t) (P (c t).2)
  have hJ (t:ℝ) (ht:t∈Icc (0:ℝ) 1) := hLaw (y t) (hGraph t ht).1
  have hX (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : DifferentiableAt ℝ X (y t) :=
    (hJ t ht).1.differentiableAt (by norm_num)
  have hk (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : DifferentiableAt ℝ k (X (y t)) :=
    (hJ t ht).2.1.differentiableAt (by norm_num)
  have hη : ContinuousOn b (Icc (0:ℝ) 1) := by
    intro t ht
    have hpos : ContinuousAt y t := P.continuous.continuousAt.comp (hc.position_jet ht).continuousAt
    have hu : ContinuousAt (fun s:ℝ => P (c s).2) t :=
      P.continuous.continuousAt.comp (hc.velocity_jet ht).continuousAt
    exact (((hJ t ht).2.2.1.continuousAt.comp hpos).clm_apply hu).continuousWithinAt
  have hL := other_end_actual_recurrent_sheet_normal_has_the_induced_native_covariant_time_derivative
    G P X k η c (fun _ ht => hc.position_jet ht) hX hk (fun t ht => (hGraph t ht).2)
    (fun t ht => (hJ t ht).2.2.2.2.2.1)
  have hLight (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : let B:=chartB G (c t).1
      (∀ u v,B u v=B v u) ∧ B (L t) (L t)=0 ∧ (∃ w,B (L t) w≠0) ∧
        ∃ U V, LightScreen B (L t) U V := by
    dsimp only
    refine ⟨(hG _ (hc t ht).1).2.2,?_,⟨eAxis 0,?_⟩,hFrame (c t).1 (hc t ht).1 (L t)⟩
    · change chartB G (c t).1 (k (c t).1) (k (c t).1)=0
      rw [(hGraph t ht).2]; exact (hJ t ht).2.2.2.1
    · change chartB G (c t).1 (k (c t).1) (eAxis 0)≠0
      rw [(hGraph t ht).2]; exact (hJ t ht).2.2.2.2.1.trans_ne one_ne_zero
  exact other_end_actual_recurrent_null_radial_arc_gives_the_original_line_and_the_same_curvature_eigenvalue
    G O X k y c K b hc hG hS hK hη hL hLight hInit (fun t ht => (hGraph t ht).2)
    (fun t ht => hRpoint (y t) (hGraph t ht).1)

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_radial_graph_transports_the_true_generator_and_both_tangent_curvature_readings
