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
/-- One small local transfer. Substitution of a graph identification
takes place with the metric, normal and events all still abstract. -/
theorem other_end_actual_radial_curvature_at_the_same_event_transfers_to_a_parallel_multiple
    (G:Cov2) (k:SpaceTimeModel→SpaceTimeModel) (x y K:SpaceTimeModel) (h:x=y)
    (hRad:∀ w,chartB G y (k y) w=0 → ∃ d:ℝ,-chartR G y (k y) w w=d • k y)
    (hLine:∃ a:ℝ,K=a • k x) :
    ∀ w,chartB G x (k x) w=0 →
      ∃ d:ℝ,-chartR G x (k x) w w=d • k x ∧ -chartR G x K w w=d • K := by
  subst y
  intro w hw
  obtain ⟨d,hd⟩:=hRad w hw
  exact ⟨d,hd,other_end_actual_original_chart_radial_curvature_transfers_with_the_identical_coefficient G x (k x) K w d hLine hd⟩

theorem other_end_actual_recurrent_null_radial_arc_gives_the_original_line_and_the_same_curvature_eigenvalue
    (G:Cov2) (O:Set SpaceTimeModel) (X:SpaceModel→SpaceTimeModel) (k:SpaceTimeModel→SpaceTimeModel)
    (y:ℝ→SpaceModel) (c:ℝ→GeodesicState) (K:ℝ→SpaceTimeModel) (b:ℝ→ℝ)
    (hc:TrueGeodesicArc G O c (Icc (0:ℝ) 1)) (hG:RegularWrittenMetric G O)
    (hS:∀ x i j,G x i j=G x j i) (hK:ParallelAlong G c K) (hη:ContinuousOn b (Icc (0:ℝ) 1))
    (hL:∀ t∈Icc (0:ℝ) 1,CovDerivAt G c (fun u => k (c u).1) (b t • k (c t).1) t)
    (hLight:∀ t∈Icc (0:ℝ) 1,let B:=chartB G (c t).1
      (∀ u v,B u v=B v u) ∧ B (k (c t).1) (k (c t).1)=0 ∧ (∃ w,B (k (c t).1) w≠0) ∧
      ∃ U V,LightScreen B (k (c t).1) U V)
    (hInit:∃ a:ℝ,K 0=a • k (c 0).1)
    (hGraph:∀ t∈Icc (0:ℝ) 1,(c t).1=X (y t))
    (hR:∀ t∈Icc (0:ℝ) 1,∀ v,chartB G (X (y t)) (k (X (y t))) v=0 →
      ∃ d:ℝ,-chartR G (X (y t)) (k (X (y t))) v v=d • k (X (y t))) :
    ∀ t∈Icc (0:ℝ) 1,
      (∃ a:ℝ,K t=a • k (c t).1) ∧
      (∀ v,chartB G (c t).1 (k (c t).1) v=0 → chartB G (c t).1 (K t) v=0) ∧
      ∀ v,chartB G (c t).1 (k (c t).1) v=0 →
        ∃ d:ℝ,-chartR G (c t).1 (k (c t).1) v v=d • k (c t).1 ∧
          -chartR G (c t).1 (K t) v v=d • K t := by
  let L:=fun t:ℝ => k (c t).1
  obtain ⟨a,ha⟩ := hInit
  have ht₀ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h₀ : chartB G (c 0).1 (L 0) (L 0)=0 := (hLight 0 ht₀).2.1
  have hKL : chartB G (c 0).1 (K 0) (L 0)=0 := by
    change K 0=a • L 0 at ha
    rw [ha,map_smul,smul_apply,smul_eq_mul,h₀,mul_zero]
  have hKK : chartB G (c 0).1 (K 0) (K 0)=0 := by
    change K 0=a • L 0 at ha
    calc
      _ = chartB G (c 0).1 (K 0) (a • L 0) := congrArg (fun u => chartB G (c 0).1 (K 0) u) ha
      _ = 0 := by rw [map_smul,smul_eq_mul,hKL,mul_zero]
  have hPay := other_end_actual_radially_transported_null_generator_annihilates_the_entire_original_recurrent_screen
    hc hG hS K L b hK hη hL hKL hKK hLight
  intro t ht
  obtain ⟨hkk,hkl,hTan⟩ := hPay t ht
  obtain ⟨hs,hll,⟨w,hw⟩,U,V,hUV⟩ := hLight t ht
  have hLine := other_end_actual_lorentz_radical_retains_its_actual_multiple _ (L t) U V (K t)
    hUV hs hll hw ((hs _ _).trans hkl) hkk
  exact ⟨hLine,hTan,other_end_actual_radial_curvature_at_the_same_event_transfers_to_a_parallel_multiple
    G k (c t).1 (X (y t)) (K t) (hGraph t ht) (hR t ht) hLine⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_radial_curvature_at_the_same_event_transfers_to_a_parallel_multiple
#print axioms EMClassification.other_end_actual_recurrent_null_radial_arc_gives_the_original_line_and_the_same_curvature_eigenvalue
