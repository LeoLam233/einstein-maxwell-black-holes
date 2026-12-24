import TOD6_OTHER_END_ACTUAL_ACTUAL_CORNER_CURVE_UNIFORM_CARTESIAN_ACCELERATION_AND_LOG_GAP_PRICE_R3
import TOD6_OTHER_END_ACTUAL_RADIUS_TIMES_THE_NATIVE_CARTESIAN_ACCELERATION_PRICE_IS_SMALL
import TOD6_OTHER_END_ACTUAL_CARTESIAN_ESCAPE_RADIUS_SECOND_R3
import TOD6_OTHER_END_ACTUAL_ALL_FAR_PHYSICAL_UNIT_TANGENTS_HAVE_THREE_QUARTERS_CARTESIAN_SQUARE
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


/-- On every actual sufficiently remote retained unit corner arc, the
squared Cartesian radius has second derivative at least one, uniformly. -/
theorem OriginalKIDEndContext.other_end_actual_true_remote_unit_corner_has_strictly_convex_squared_radius
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
      ∀ (c : ℝ → SpaceModel) (t : ℝ), c t=B.c.x → ContDiffAt ℝ 2 c t →
      (∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0) →
      (∀ᶠ z in 𝓝 t, Q.raw.otherEndActualCutBilinear Q.selectedEnd (c z) (deriv c z) (deriv c z)=1) →
      1 ≤ deriv (deriv (fun z => ‖c z‖^2)) t := by
  obtain ⟨r,hr,C,_,hPrice⟩ := Q.other_end_actual_physical_corner_coordinate_acceleration_and_log_gap_have_uniform_AF_price
  obtain ⟨b,_,hSmall⟩ := other_end_actual_radial_times_cartesian_acceleration_price_eventually_small
    C Q.selectedEnd.exponent (1/4) Q.selectedEnd.af.1 (by norm_num)
  obtain ⟨k,hEu⟩ := Q.raw.other_end_actual_all_far_physical_unit_tangents_have_euclidean_square_at_least_three_quarters Q.selectedEnd
  let R := max (max r b) k
  refine ⟨R,hr.trans ((le_max_left r b).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX hSm c t he hc hz hu
  obtain ⟨ha,_⟩ := hPrice x₀ s B (((le_max_left r b).trans (le_max_left _ _)).trans_lt hX) hSm c t he hc hz hu
  have hc₁ : ContDiffAt ℝ 1 c t := hc.of_le (by norm_num)
  have hV : ∀ᶠ z in 𝓝 t, HasDerivAt c (deriv c z) z :=
    (hc₁.eventually (by decide)).mono fun _ h => h.differentiableAt_one.hasDerivAt
  have hU := hu.self_of_nhds
  rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric] at hU
  have hR : k<‖c t‖ := he.symm ▸ (le_max_right _ _).trans_lt hX
  apply other_end_actual_escape_radial_acceleration_lower c (deriv c) (deriv (deriv c) t) t hV
    (hc.derivWithin (m:=1) (by decide)).differentiableAt_one.hasDerivAt
    (hEu (c t) hR (deriv c t) hU)
  rw [he]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
    (hSmall ‖B.c.x‖ (((le_max_right r b).trans (le_max_left _ _)).trans_lt hX)).le

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_remote_unit_corner_has_strictly_convex_squared_radius
