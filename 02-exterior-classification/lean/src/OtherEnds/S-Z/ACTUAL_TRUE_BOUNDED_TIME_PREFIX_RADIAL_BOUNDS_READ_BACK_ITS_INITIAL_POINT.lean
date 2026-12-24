import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_MARKED_PREFIX_HAS_PHYSICAL_OUTWARD_RADIAL_GROWTH_AND_FINITE_SPEED
import TOD6_OTHER_END_ACTUAL_TRUE_MARKED_PREFIX_AND_ITS_ORIGINAL_BOUNDED_TIME_RADIAL_SLAB
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The same prefix and each of its intermediate physical positions are
confined to the quantitative moving annulus; there is no exterior-flow
completeness assumption. -/
theorem OriginalKIDEndContext.other_end_actual_true_prefix_has_all_time_radial_bounds
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s A : ℝ, R≤A →
      ∀ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (b : ℝ), 0≤b →
      0≤deriv (fun t => ‖c t‖^2) 0 →
      (∀ t∈Icc 0 b, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t) →
      ∀ t∈Icc 0 b, ‖c 0‖^2 + t^2/2 ≤ ‖c t‖^2 ∧ ‖c t‖≤‖c 0‖+2*t := by
  obtain ⟨R,hR,h⟩ := Q.other_end_actual_every_true_marked_arc_has_native_speed_and_radial_convexity
  refine ⟨R,hR,?_⟩
  intro x₀ s A hA c l b hb h₀ hLoc
  apply other_end_actual_genuine_smooth_curve_with_radial_acceleration_and_speed_bound_stays_in_one_annulus c b hb
    (fun t ht => (hLoc t ht).1) (fun t ht => (h x₀ s A hA c l t (hLoc t ht)).1) _ h₀
  intro t ht
  exact (h x₀ s A hA c l t (hLoc t ⟨ht.1.le,ht.2.le⟩)).2

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_prefix_has_all_time_radial_bounds
