import TOD6_OTHER_END_ACTUAL_TRUE_CORNERS_FORCE_BOTH_TEST_SHEETS_TO_VANISH
import TOD6_OTHER_END_ACTUAL_SMALL_ANGLE_PHYSICAL_ROOM_GIVES_SAME_NATIVE_RANK_TEST
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_REAL_CUT_ROWS_PERSIST_ON_NATIVE_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_OWN_CUT_BOUNDARY_WEAK_SIGN_READ_R2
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


/-- Reverse direction of the actual corner chart: a nearby genuine small
angle state of the same marked side lies on both defining equations of
this room. This lets a later local chart differentiate the same old arc
after changing the function representatives, including at its endpoint. -/
theorem OriginalKIDEndContext.other_end_actual_every_near_retained_original_corner_is_a_double_zero_of_this_same_sheet_room
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∀ᶠ y in 𝓝 B.c.x, ∀ C : OtherEndOriginalCornerSheetRoom Q x₀ s,
        C.c.x=y → C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι y) →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w) < 1 →
        B.f y=0 ∧ B.g y=0 := by
  obtain ⟨R,hr,hT⟩ := Q.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
  refine ⟨R,hr,?_⟩
  intro x₀ s B hX hSmall
  obtain ⟨u,w,hF,hG,hW⟩ := hT x₀ s B hX hSmall
  have jC : ContinuousAt Q.selectedEnd.ι B.c.x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (hr.trans_lt hX))).continuousAt
  have hf₁ : ContDiffAt ℝ 1 B.f B.c.x := B.f_smooth.of_le (by simp)
  have hg₁ : ContDiffAt ℝ 1 B.g B.c.x := B.g_smooth.of_le (by simp)
  have hTr := other_end_actual_true_two_cut_rows_keep_their_genuine_double_zero_test
    B.f B.g B.c.x u w hf₁ hg₁ hF hG hW
  have hFar : ∀ᶠ y in 𝓝 B.c.x, R<‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hX
  filter_upwards [hFar,jC (B.W_open.mem_nhds B.here),hTr,hf₁.eventually (by decide),
    hg₁.eventually (by decide),eventually_eventually_nhds.mpr B.signs] with y hy hWin hRank hf hg hSign
  intro C hEq hLab hSm
  subst y
  obtain ⟨a,b,ha,_,hb⟩ := hRank
  obtain ⟨u',w',hp,hq,hq'⟩ := hT x₀ s C hy hSm
  have hCW : C.c.l ∈ OriginalExteriorSideGerm.sideWindow B.W B.A := by
    have hPoint : C.c.l.point ∈ B.W := C.c.marked.symm ▸ hWin
    refine ⟨hPoint,?_⟩
    change B.A ∈ C.c.l.germ
    rw [hLab]; exact self_mem_nhdsWithin
  obtain ⟨hfGe,hgGe,_⟩ := Q.raw.other_end_actual_own_cut_component_boundary_reads_two_written_weak_signs
    Q.selectedEnd x₀ C.c.l C.c.x (hr.trans_lt hy) C.c.marked C.c.outside_boundary C.c.in_component_closure
    B.W B.A B.W_open B.A_open B.inside hCW B.f B.g hf.continuousAt hg.continuousAt hSign
  have hj : ContinuousAt Q.selectedEnd.ι C.c.x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans_lt hy))).continuousAt
  have hFilters : 𝓝[B.A] (Q.selectedEnd.ι C.c.x) = 𝓝[C.A] (Q.selectedEnd.ι C.c.x) := hLab.symm.trans C.germ
  have hh := hj.tendsto.eventually (nhdsWithin_eq_iff_eventuallyEqSet.mp hFilters)
  apply other_end_actual_independent_true_corner_germ_forces_both_local_signed_constraints_zero
    B.f B.g C.f C.g C.c.x hf.differentiableAt_one hg.differentiableAt_one
    (C.f_smooth.differentiableAt (by simp)) (C.g_smooth.differentiableAt (by simp))
    C.f0 C.g0 u' w' a b hp hq hq' ha hb hfGe hgGe
  filter_upwards [hSign,hh,C.signs] with z hz hZ hC
  exact hz.symm.trans ((Iff.of_eq hZ).trans hC)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_every_near_retained_original_corner_is_a_double_zero_of_this_same_sheet_room
