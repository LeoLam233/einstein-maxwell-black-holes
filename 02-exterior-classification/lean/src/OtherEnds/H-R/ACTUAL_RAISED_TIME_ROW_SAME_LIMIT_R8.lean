import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_SMOOTH_R6
import TOD6_OTHER_END_ACTUAL_HODGE_IN_SAME_LIMITING_END_FRAME_R4
open Set Filter Function Matrix EMClassification.Tod4
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- The physical spatial field read from the fixed marked time row
converges with the same metric, inverse, and native two-form. No
independent limiting observer or rotation is introduced. -/
theorem other_end_actual_raised_time_row_has_same_native_limit
    {X : Type*} (l : Filter X) (g F : X → FourMatrix)
    (g₀ F₀ : FourMatrix) (s : ℝ) (dual : Bool)
    (hG : ∀ i j, Tendsto (fun x => g x i j) l (𝓝 (g₀ i j)))
    (hI : ∀ i j, Tendsto (fun x => (g x)⁻¹ i j) l (𝓝 (g₀⁻¹ i j)))
    (hF : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (F₀ i j))) :
    Tendsto (fun x => WithLp.toLp 2 (fun i : Ix3 => otherEndNativeRaisedTimeRow s dual i (g x,F x)))
      l (𝓝 (WithLp.toLp 2 (fun i : Ix3 => otherEndNativeRaisedTimeRow s dual i (g₀,F₀)) : SpaceModel)) := by
  have hDual := other_end_actual_oriented_hodge_tends_in_same_end_frame l g F g₀ F₀ s hG hI hF
  have hComp (i : Ix3) :
      Tendsto (fun x => otherEndNativeRaisedTimeRow s dual i (g x,F x)) l
        (𝓝 (otherEndNativeRaisedTimeRow s dual i (g₀,F₀))) := by
    unfold otherEndNativeRaisedTimeRow
    apply tendsto_finsetSum _
    intro j _
    apply (hI i.succ j.succ).mul
    cases dual
    · exact hF 0 j.succ
    · exact hDual 0 j.succ
  have hPi := tendsto_pi_nhds.mpr hComp
  have hLp : Continuous (WithLp.toLp 2 : (Ix3 → ℝ) → SpaceModel) := PiLp.continuous_toLp 2 (fun _ : Ix3 => ℝ)
  exact (hLp.tendsto _).comp hPi
end
end EMClassification
#print axioms EMClassification.other_end_actual_raised_time_row_has_same_native_limit
