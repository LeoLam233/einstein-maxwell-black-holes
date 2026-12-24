import TOD4_TOD5_S1_ACTUAL_A_LOCAL_TRUE_QUOTIENT_SCREEN_READS_THE_SAME_CLOSED_VISIBLE_GAP_EVEN_WITH_LARGER_CAPS
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

/-- Replacing the exact roots by the small product's roots
does not create a different closed base. Its strictly positive
visible gap already agrees in the real short chart, and the
computed regularity of the very same small physical corner
pays the missing collapsed fibre. -/
theorem actualS1_clipped_native_weak_rectangle_reads_its_exact_closed_visible_screen_in_the_unchanged_short_chart
    {Q : Type*} [TopologicalSpace Q]
    (D : Set Q) (V W : Set SpaceModel) (Wo : IsOpen W) (WV : W⊆V)
    (β : V→Q) (BE : IsOpenEmbedding β)
    (E U : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle E U p a)
    (WR : W⊆ball p R.r)
    (pos : ∀ y : V,y.val∈W→(β y∈D↔R.lo y.val<R.hi y.val))
    (x : V) (X : x.val∈W) :
    β x∈closure D↔R.lo x.val≤R.hi x.val := by
  let h := R.hi-R.lo
  have HC : ContinuousOn h W := (R.hi_smooth.sub R.lo_smooth).continuousOn.mono WR
  have simple (y : SpaceModel) (Y : y∈W) (H : h y=0) :
      DifferentiableAt ℝ h y∧fderiv ℝ h y≠0 := by
    rcases R.natural with gap|edge
    · have L : 0<h y := sub_pos.mpr (gap y (WR Y))
      exact ((ne_of_gt L) H).elim
    · exact ⟨((R.hi_smooth.sub R.lo_smooth).contDiffAt
        (isOpen_ball.mem_nhds (WR Y))).differentiableAt (by simp), (edge.2.2 y (WR Y)).2.2⟩
  have read : ∀ y : V,y.val∈W→(β y∈D↔0<h y.val) := fun y Y=>(pos y Y).trans sub_pos.symm
  exact (actualS1_local_positive_gap_in_a_true_quotient_chart_reads_the_closed_visible_base_without_any_redefined_quotient
    D V W Wo WV β BE h HC simple read x X).trans sub_nonneg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_clipped_native_weak_rectangle_reads_its_exact_closed_visible_screen_in_the_unchanged_short_chart
