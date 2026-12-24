import TOD6_OTHER_END_ACTUAL_TRUE_CORNERS_FORCE_BOTH_TEST_SHEETS_TO_VANISH
import TOD6_OTHER_END_ACTUAL_SMALL_ANGLE_PHYSICAL_ROOM_GIVES_SAME_NATIVE_RANK_TEST
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_REAL_CUT_ROWS_PERSIST_ON_NATIVE_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_OWN_CUT_BOUNDARY_WEAK_SIGN_READ_R2
import TOD6_OTHER_END_ACTUAL_SAME_ORIGINAL_QUADRANT_HAS_ONE_UNORDERED_INWARD_NORMAL_SUM_R2
import TOD6_OTHER_END_ACTUAL_BOTH_CANONICAL_SHEET_UNIT_NORMALS_ARE_SAME_NATIVE_HORIZON_DIRECTIONS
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
theorem OriginalKIDEndContext.other_end_actual_all_near_corners_read_their_same_vector_gap_in_one_fixed_pair_of_sheets
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∀ᶠ y in 𝓝 B.c.x, ∀ C : OtherEndOriginalCornerSheetRoom Q x₀ s,
        C.c.x=y → C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι y) →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w) < 1 →
        B.f y=0 → B.g y=0 →
        let I := fun z => (Q.endMetric z)⁻¹
        otherEndWrittenUnitConormal I B.f y + otherEndWrittenUnitConormal I B.g y = C.c.w-C.c.v := by
  obtain ⟨r,hr,hT⟩ := Q.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
  obtain ⟨r',_,hV⟩ := Q.other_end_actual_both_canonical_sheet_units_are_the_original_inward_directions
  let R := max r r'
  have hR : Q.selectedEnd.R₀ ≤ R := hr.trans (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro x₀ s B hX hSmall
  obtain ⟨u,w,hF,hG,hW⟩ := hT x₀ s B ((le_max_left r r').trans_lt hX) hSmall
  have hf₁ : ContDiffAt ℝ 1 B.f B.c.x := B.f_smooth.of_le (by simp)
  have hg₁ : ContDiffAt ℝ 1 B.g B.c.x := B.g_smooth.of_le (by simp)
  have hTr := other_end_actual_true_two_cut_rows_keep_their_genuine_double_zero_test
    B.f B.g B.c.x u w hf₁ hg₁ hF hG hW
  have hFar : ∀ᶠ y in 𝓝 B.c.x, R<‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hX
  filter_upwards [hFar,hTr,hf₁.eventually (by decide),hg₁.eventually (by decide),
    eventually_eventually_nhds.mpr B.signs] with y hy hRank hf hg hSign
  intro C hEq hLab hSm hf0 hg0
  subst y
  obtain ⟨a,b,ha,ha',hb⟩ := hRank
  obtain ⟨u',w',hp,hq,hq'⟩ := hT x₀ s C ((le_max_left r r').trans_lt hy) hSm
  have hj : ContinuousAt Q.selectedEnd.ι C.c.x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR.trans_lt hy))).continuousAt
  have hFilters : 𝓝[B.A] (Q.selectedEnd.ι C.c.x) = 𝓝[C.A] (Q.selectedEnd.ι C.c.x) := hLab.symm.trans C.germ
  have hh := hj.tendsto.eventually (nhdsWithin_eq_iff_eventuallyEqSet.mp hFilters)
  have eqS : ∀ᶠ z in 𝓝 C.c.x, (0 < B.f z ∧ 0 < B.g z) ↔ (0 < C.f z ∧ 0 < C.g z) := by
    filter_upwards [hSign,hh,C.signs] with z hz hZ hC
    exact hz.symm.trans ((Iff.of_eq hZ).trans hC)
  let I := fun z => (Q.endMetric z)⁻¹
  have hSwap := other_end_actual_same_true_quadrant_has_identical_sum_of_both_inward_unit_vectors
    I B.f B.g C.f C.g C.c.x a b u' w' hf.differentiableAt_one hg.differentiableAt_one
    (C.f_smooth.differentiableAt (by simp)) (C.g_smooth.differentiableAt (by simp))
    hf0 hg0 C.f0 C.g0 eqS ha ha' hb hp hq hq'
  obtain ⟨h₁,h₂⟩ := hV x₀ s C ((le_max_right r r').trans_lt hy)
  change otherEndWrittenUnitConormal I B.f C.c.x + otherEndWrittenUnitConormal I B.g C.c.x = _
  rw [←hSwap,h₁,h₂,sub_eq_add_neg,add_comm]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_all_near_corners_read_their_same_vector_gap_in_one_fixed_pair_of_sheets
