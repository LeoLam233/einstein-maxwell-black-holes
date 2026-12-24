import TOD6_OTHER_END_ACTUAL_TRUE_REMOTE_UNIT_CORNER_ARCS_HAVE_STRICTLY_CONVEX_SQUARED_RADIUS
import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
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


/-- Pointwise inequalities on a genuine retained arc. Quantification over
all rooms was eliminated using the local marker; the lower and upper
bounds concern the very same physical unit trajectory. -/
theorem OriginalKIDEndContext.other_end_actual_every_true_marked_arc_has_native_speed_and_radial_convexity
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s A : ℝ, R≤A →
      ∀ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (t : ℝ),
      OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t →
        ‖deriv c t‖≤2 ∧ 1≤deriv (deriv (fun z => ‖c z‖^2)) t := by
  obtain ⟨a,ha,hConv⟩ := Q.other_end_actual_true_remote_unit_corner_has_strictly_convex_squared_radius
  obtain ⟨b,_,hZero⟩ := Q.other_end_actual_intrinsic_marked_arc_at_a_corner_lies_in_its_two_fixed_sheets
  obtain ⟨k,_,hF⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  let R := max a (max b k)
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x₀ s A hA c l t ht
  obtain ⟨hRad,hUnit,B,hx,hl,hSm⟩ := ht.2.2.self_of_nhds
  have ha' : a<‖c t‖ := ((le_max_left _ _).trans hA).trans_lt hRad
  have hb' : b<‖c t‖ := (((le_max_left _ _).trans (le_max_right _ _)).trans hA).trans_lt hRad
  have hk' : k<‖c t‖ := (((le_max_right _ _).trans (le_max_right _ _)).trans hA).trans_lt hRad
  have hL := hF (c t) hk' (deriv c t)
  rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric] at hUnit
  rw [hUnit] at hL
  refine ⟨?_,hConv x₀ s B (hx.symm ▸ ha') hSm c t hx.symm ht.1
    (hZero x₀ s A c l t ht B hx hl (hx.symm ▸ hb') hSm) (ht.2.2.mono (fun _ hz => hz.2.1))⟩
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<‖deriv c t‖+2 by positivity)]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_every_true_marked_arc_has_native_speed_and_radial_convexity
