import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_LABEL_IS_CONTINUOUS_ON_THE_ENTIRE_LOCAL_CORNER_ROOM
import TOD6_OTHER_END_ACTUAL_SMALL_ANGLE_PHYSICAL_ROOM_GIVES_SAME_NATIVE_RANK_TEST
import TOD6_OTHER_END_ACTUAL_INDEPENDENT_TRUE_DOUBLE_ZERO_LABEL_IS_BOTH_ORIGINAL_HORIZONS_R2
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_REAL_CUT_ROWS_PERSIST_ON_NATIVE_NEIGHBORHOOD_R2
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
  [MeasurableSpace M] [BorelSpace M]


/-- Every nearby zero of this pair of actual sheets is on both original
horizons with the original labelled side and component. Corner persistence
is concluded by excluding every smooth single-sheet germ, not assumed. -/
theorem OriginalKIDEndContext.other_end_actual_true_angle_arc_carries_one_continuous_original_label_on_a_whole_neighborhood
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∃ L : SpaceModel → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        L B.c.x=B.c.l ∧ (∀ᶠ y in 𝓝 B.c.x, ContinuousAt L y) ∧
        ∀ᶠ y in 𝓝 B.c.x, B.f y=0 → B.g y=0 →
          (L y).point=Q.selectedEnd.ι y ∧ (L y).germ=𝓝[B.A] (Q.selectedEnd.ι y) ∧
          (L y).point ∉ Q.raw.outside ∧ L y ∈ closure {k | ∃ t ∈ Q.raw.cutComponent x₀, t.val=k.point} ∧
          (L y).point ∈ Q.raw.HplusClosed ∧ (L y).point ∈ Q.raw.HminusClosed := by
  obtain ⟨r₁,hr₁,hL⟩ := Q.other_end_actual_marked_component_has_a_continuous_label_section_near_each_original_corner_double_zero
  obtain ⟨r₂,_,hT⟩ := Q.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
  obtain ⟨r₃,_,hBoth⟩ := Q.other_end_actual_independent_cut_double_zero_is_both_original_horizons
  let R := max (max r₁ r₂) r₃
  refine ⟨R,hr₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX hSmall
  have h₁ : r₁ < ‖B.c.x‖ := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₂ : r₂ < ‖B.c.x‖ := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₃ : r₃ < ‖B.c.x‖ := (le_max_right _ _).trans_lt hX
  obtain ⟨L,hl,hLC,hMark⟩ := hL x₀ s B h₁
  obtain ⟨u,w,hF,hG,hW⟩ := hT x₀ s B h₂ hSmall
  have hf₁ : ContDiffAt ℝ 1 B.f B.c.x := B.f_smooth.of_le (by simp)
  have hg₁ : ContDiffAt ℝ 1 B.g B.c.x := B.g_smooth.of_le (by simp)
  have hTr := other_end_actual_true_two_cut_rows_keep_their_genuine_double_zero_test
    B.f B.g B.c.x u w hf₁ hg₁ hF hG hW
  have hFar : ∀ᶠ y in 𝓝 B.c.x, r₃ < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds h₃
  refine ⟨L,hl,hLC,?_⟩
  filter_upwards [hFar,hTr,hMark,hf₁.eventually (by decide),hg₁.eventually (by decide),
    eventually_eventually_nhds.mpr B.signs] with y hy hR hM hf hg hSide
  intro hF0 hG0
  obtain ⟨hp,hGerm,ho,hCl⟩ := hM hF0 hG0
  obtain ⟨u,w,hFu,hGu,hGw⟩ := hR
  exact ⟨hp,hGerm,ho,hCl,hBoth y hy (L y) hp ho B.A hGerm B.f B.g hSide hF0 hG0
    hf.differentiableAt_one hg.differentiableAt_one u w hFu hGu hGw⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_angle_arc_carries_one_continuous_original_label_on_a_whole_neighborhood
