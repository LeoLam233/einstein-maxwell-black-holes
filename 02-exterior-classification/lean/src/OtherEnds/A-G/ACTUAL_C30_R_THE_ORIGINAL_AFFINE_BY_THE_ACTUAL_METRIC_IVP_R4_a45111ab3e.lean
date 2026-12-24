import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
import RAY_ACTUAL_SHORTER_RELATIONS_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput GeodesicPath
attribute [local instance] actualPathCoverTopology
theorem ClassificationInput.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k:TVec p):
    ∃d:ℝ,0<d ∧ Ioo (-d) d⊆H.originalCenteredAffineDomain (p,k):=by
  classical
  let e:=extChartAt STModel p
  have own:p∈e.source:=mem_extChartAt_source p
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.rfl) (e p) (e.map_source own)
  let V:=chartForward p p k
  let v:=fun s:ℝ=>(e p,s • V)
  have range0:v 0∈A.domain:=by simpa only [v,zero_smul] using A.domain_mem
  have ct:Continuous v:=continuous_const.prodMk (continuous_id.smul continuous_const)
  obtain ⟨δ,δp,small⟩:=Metric.mem_nhds_iff.mp (ct.continuousAt.eventually (A.domain_open.mem_nhds range0))
  let d:=δ/2
  have dp:0<d:=half_pos δp
  have hd:v d∈A.domain:=small (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos dp] using (half_lt_self δp))
  let u:=v d
  let c:=phaseOut p ∘ A.unitArc u
  have g(s:ℝ)(hs:s∈Icc (-1:ℝ) 1):H.GeoAt c s:=by
    have h:=A.unitArc_true hd s hs
    exact H.geoAt_out h.1 h.2
  have start:c 0=(p,d • k):=by
    change phaseOut p (A.unitArc u 0)=(p,d • k)
    rw [A.unitArc_zero]
    have uv:u=phaseIn p (p,d • k):=by change (e p,d • V)=(e p,chartForward p p (d • k));rw [map_smul]
    rw [uv];exact phaseOut_in p own
  let P:H.OriginalAffineCenteredNativePatch (p,k):={
    lo:= -d
    hi:=d
    zero:=⟨neg_lt_zero.mpr dp,dp⟩
    path:=fun s=>phaseScale d⁻¹ (c (d⁻¹*s))
    start:=by
      rw [mul_zero,start]
      change (p,d⁻¹ • (d • k))=(p,k)
      rw [inv_smul_smul₀ dp.ne']
    geo:=by
      intro s hs
      have sa:(-1:ℝ)≤d⁻¹*s:=by
        rw [←div_eq_inv_mul];apply (le_div_iff₀ dp).mpr;linarith [hs.1]
      have sb:d⁻¹*s≤1:=by
        rw [←div_eq_inv_mul];apply (div_le_iff₀ dp).mpr;linarith [hs.2]
      exact (g _ ⟨sa,sb⟩).affine_scale }
  exact ⟨d,dp,fun _ ht=>⟨P,ht⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis
