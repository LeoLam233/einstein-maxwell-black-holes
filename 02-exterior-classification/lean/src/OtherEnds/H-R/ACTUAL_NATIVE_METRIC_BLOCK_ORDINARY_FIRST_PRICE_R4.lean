import TOD6_OTHER_END_ACTUAL_MATRIX_DERIVATIVE_BOUND_SAME_ENTRIES_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_METRIC_BLOCK
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2
import TOD2_ANY_END_KID_20_R3
open Set Filter Function
open scoped Topology Manifold Matrix ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual native spacetime metric block on the original initial
cut, using the moving unit normal and the original coordinate legs,
has the same ordinary first derivative price as its spatial block. -/
theorem OriginalKIDEndContext.other_end_actual_native_metric_block_ordinary_first_price
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ max Q.R 1, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      DifferentiableAt ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeFrameMetric y i j) x ∧
      ‖fderiv ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeFrameMetric y i j) x‖ ≤ C*‖x‖^(-1-Q.selectedEnd.exponent) := by
  obtain ⟨R,hR,hBox⟩ := Q.norm_original_far_selected_chart_supply
  obtain ⟨b,_,hBlock⟩ := Q.actual_other_end_native_metric_is_original_cut_block
  have AF : AFFalloff Q.selectedEnd.R₀ Q.selectedEnd.exponent Q.endMetric Q.endSecond := Q.selectedEnd.af
  obtain ⟨C,hC,hAF⟩ := original_AFFalloff_one_coefficient AF
  refine ⟨max R b,hR.trans (le_max_left _ _),C,hC,?_⟩
  intro x hx
  let p := Q.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm Q p R
  obtain ⟨_,hxO,hRad,hChart,_,_⟩ := hBox x ((le_max_left _ _).trans_lt hx)
  have hx0 : 0 < ‖x‖ :=
    zero_lt_one.trans (lt_of_le_of_lt (le_trans (le_max_right Q.R 1) hR) ((le_max_left _ _).trans_lt hx))
  have hAFH := (hAF x (Q.beyond_original_radius.trans (hRad x hxO)) hx0).1
  let w : ℝ := ‖x‖^(-1-Q.selectedEnd.exponent)
  have hw : 0 ≤ C*w := mul_nonneg hC.le (Real.rpow_nonneg hx0.le _)
  have hDiff (i j : Ix3) : DifferentiableAt ℝ (fun y => Q.endMetric y i j) x :=
    (Q.norm_actual_original_endMetric_contDiffAt_top p (hRad x hxO) (hChart x hxO) i j).differentiableAt (by simp)
  have hBase (i j : Ix3) : ‖fderiv ℝ (fun y => Q.endMetric y i j) x‖ ≤ C*w := by
    have hWord := hAFH i j 1 (by decide)
    rw [norm_iteratedFDeriv_one,((hDiff i j).hasFDerivAt.sub_const _).fderiv] at hWord
    simpa only [Nat.cast_one,show -Q.selectedEnd.exponent-1 = -1-Q.selectedEnd.exponent by ring,w] using hWord
  let B := fun y (i j : Ix4) => otherEndNormalCutBlock (Q.endMetric y) i j
  have he : (fun y (i j : Ix4) => Q.actualOtherEndNativeFrameMetric y i j) =ᶠ[𝓝 x] B := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem ((le_max_right R b).trans_lt hx)] with y hy
    exact congrArg (fun A : Matrix Ix4 Ix4 ℝ => fun i j => A i j) (hBlock y hy)
  have hBD (i j : Ix4) : DifferentiableAt ℝ (fun y => B y i j) x := by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Fin.cases (differentiableAt_const (-1)) (fun _ => differentiableAt_const 0) j
    · exact Fin.cases (differentiableAt_const 0) (fun j' => hDiff i' j') j
  have hBN (i j : Ix4) : ‖fderiv ℝ (fun y => B y i j) x‖ ≤ C*w := by
    have hZ (t : ℝ) : ‖fderiv ℝ (fun _ : SpaceModel => t) x‖ ≤ C*w := by simpa using hw
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Fin.cases (hZ (-1)) (fun _ => hZ 0) j
    · exact Fin.cases (hZ 0) (fun j' => hBase i' j') j
  obtain ⟨hD,hB⟩ := other_end_actual_matrix_derivative_bound_from_same_entries B x (C*w) hw hBD hBN
  refine ⟨hD.congr_of_eventuallyEq he,?_⟩
  rwa [he.fderiv_eq]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_metric_block_ordinary_first_price