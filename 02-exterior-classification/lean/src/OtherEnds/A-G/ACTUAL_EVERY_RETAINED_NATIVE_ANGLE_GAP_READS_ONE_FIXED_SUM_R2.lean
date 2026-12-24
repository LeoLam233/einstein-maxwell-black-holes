import TOD6_OTHER_END_ACTUAL_GENUINE_CORNER_GAP_VECTOR_LIVES_IN_THE_SAME_FIXED_SHEET_PAIR_R3
import TOD6_OTHER_END_ACTUAL_ALL_NEAR_RETAINED_TRUE_CORNERS_LIE_IN_THE_SAME_ZERO_CURVE_R2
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


/-- On the genuine local double-zero curve, changing the marked sheets of
the same component cannot change the physical gap. In a fixed pair B
it is the norm of the smooth sum of the two canonical inward normals;
at any other genuine corner C this sum is exactly C.w-C.v. -/
theorem OriginalKIDEndContext.other_end_actual_near_every_retained_original_corner_the_gap_vector_has_one_native_smooth_representative
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∀ᶠ y in 𝓝 B.c.x, ∀ C : OtherEndOriginalCornerSheetRoom Q x₀ s,
        C.c.x=y → C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι y) →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w) < 1 →
        let I := fun z => (Q.endMetric z)⁻¹
        otherEndWrittenUnitConormal I B.f y + otherEndWrittenUnitConormal I B.g y = C.c.w-C.c.v := by
  obtain ⟨r,hr,hZero⟩ := Q.other_end_actual_every_near_retained_original_corner_is_a_double_zero_of_this_same_sheet_room
  obtain ⟨b,_,hRead⟩ := Q.other_end_actual_all_near_corners_read_their_same_vector_gap_in_one_fixed_pair_of_sheets
  refine ⟨max r b,hr.trans (le_max_left _ _),?_⟩
  intro x₀ s B hX hs
  filter_upwards [hZero x₀ s B ((le_max_left r b).trans_lt hX) hs,
    hRead x₀ s B ((le_max_right r b).trans_lt hX) hs] with y hy hz
  intro C he hL hS
  obtain ⟨hf,hg⟩ := hy C he hL hS
  exact hz C he hL hS hf hg

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_near_every_retained_original_corner_the_gap_vector_has_one_native_smooth_representative
