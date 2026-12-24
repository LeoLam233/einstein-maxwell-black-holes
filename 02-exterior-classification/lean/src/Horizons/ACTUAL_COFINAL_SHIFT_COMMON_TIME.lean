import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_ALL_TIMES
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

/-- A spatially local family of original short flows has a common
short time on the compact cofinal tail. The original chart may be
changed at successive short steps. -/
theorem horizon_actual_cofinal_shift_common_time (c : ℝ → Y)
    (hA : IsCompact (horizonActualOneSidedPhaseTail c))
    (hLocal : ∀ x ∈ horizonActualOneSidedPhaseTail c,
      ∃ (U : Set Y) (τ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < τ ∧
        ∀ y ∈ U, ∀ s : ℝ, |s| < τ → ∃ z, HorizonActualCofinalShift c s y z) :
    ∀ x ∈ horizonActualOneSidedPhaseTail c, ∀ s : ℝ, ∃ y, HorizonActualCofinalShift c s x y := by
  let A := horizonActualOneSidedPhaseTail c
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  choose U τ hU hIn hτ hShift using fun x : A => hLocal x.val x.property
  let W : Set (ℝ × A) := ⋃ x : A, ball 0 (τ x) ×ˢ (Subtype.val ⁻¹' U x)
  have hW : IsOpen W := isOpen_iUnion fun x =>
    isOpen_ball.prod ((hU x).preimage continuous_subtype_val)
  have hZero (x : A) : (0,x) ∈ W := mem_iUnion.mpr ⟨x,mem_ball_self (hτ x),hIn x⟩
  obtain ⟨ε,hε,hAll⟩ := horizon_generator_compact_frame_common_open_radius W hW hZero
  apply horizon_actual_cofinal_shift_all_times c ε hε
  intro x hx s hs
  have hs' : ‖s‖ < ε := by rwa [Real.norm_eq_abs]
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hAll s hs' ⟨x,hx⟩)
  apply hShift j x hj.2 s
  simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hj.1

end
end EMClassification
#print axioms EMClassification.horizon_actual_cofinal_shift_common_time
