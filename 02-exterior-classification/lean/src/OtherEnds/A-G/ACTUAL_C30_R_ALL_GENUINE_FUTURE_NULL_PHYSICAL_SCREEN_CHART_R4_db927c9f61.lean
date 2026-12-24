import TOD6_OTHER_END_ACTUAL_ANY_TWO_GENUINE_FUTURE_NULL_HORIZON_ORBITS_AT_ONE_VISIBLE_EVENT_HAVE_POSITIVELY_PROPORTIONAL_PHYSICAL_VELOCITIES_AND_THE_IDENTICAL_OBSERVER_NORMALIZED_GENERATOR_R2
import TOD6_OTHER_END_ACTUAL_C30R_POSITIVELY_ORIENTED_REACHABILITY_ON_THE_ACTUAL_MAXIMAL_PHYSICAL_GEODESIC_IS_AN_EQUIVALENCE_RELATION_ON_ORIGINAL_SPACETIME_PHASES_R2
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

namespace ClassificationInput
def trueOrientedOrdinaryHorizonVelocity (H:ClassificationInput (M:=M) (S:=S)) (p:M)(k:TVec p):Prop:=
  H.g p k k=0 ∧ H.g p k (H.timeDirection p)<0 ∧
  ∃c:ℝ→M,c 0=p ∧ ContinuousAt c 0 ∧ (∀ᶠ t:ℝ in 𝓝 0,c t∈H.HplusClosed) ∧
     HasDerivAt (fun t:ℝ=>(extChartAt STModel p) (c t)) (chartForward p p k) 0
theorem the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)(ord:p∈H.Hplus) (k l:TVec p)
    (hk:H.trueOrientedOrdinaryHorizonVelocity p k) (hl:H.trueOrientedOrdinaryHorizonVelocity p l):
    (∃a:ℝ,0<a ∧ k=a • l) ∧
       horizonObserverNormalize (H.g p) k (H.timeDirection p)=horizonObserverNormalize (H.g p) l (H.timeDirection p) ∧
       H.originalSameOrientedAffineGenerator (p,k) (p,l):=by
  let : MeasurableSpace M:=borel M
  let : BorelSpace M:=⟨rfl⟩
  obtain ⟨nk,kf,c,c0,cc,ch,cd⟩:=hk
  obtain ⟨nl,lf,d,d0,dc,dh,dd⟩:=hl
  obtain ⟨⟨a,ap,e⟩,norm⟩:=H.other_end_actual_any_two_genuine_future_horizon_velocities_at_the_same_visible_event_are_on_the_same_positive_physical_line
    p ord.1 ord.2 k l nk nl kf lf c d c0 d0 cc dc ch dh cd dd
  obtain ⟨δ,dp,window⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis p k
  obtain ⟨P,pt⟩:=window (show (0:ℝ)∈Ioo (-δ) δ from ⟨neg_lt_zero.mpr dp,dp⟩)
  have law:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (p,k)
  refine ⟨⟨a,ap,e⟩,norm _ lf.ne,0,⟨P,pt⟩,a,ap,(law.2.2.2.1 P pt).trans ?_⟩
  rw [P.start];exact Prod.ext rfl e
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class
