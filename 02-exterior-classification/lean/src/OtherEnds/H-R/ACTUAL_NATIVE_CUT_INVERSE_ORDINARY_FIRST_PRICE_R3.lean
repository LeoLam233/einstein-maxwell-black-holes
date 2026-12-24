import TOD2_NORM_FAR_INVERSE_PRICE_R2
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

/-- The actual inverse on the same original cut has all first
ordinary derivatives at the native AF rate, in every direction. -/
theorem OriginalKIDEndContext.other_end_actual_native_cut_inverse_ordinary_first_price
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ max Q.R 1, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ → ∀ i j : Ix3,
      ContDiffAt ℝ ∞ (fun y => ((Q.endMetric y)⁻¹) i j) x ∧
      |((Q.endMetric x)⁻¹) i j| ≤ 2 ∧
      ‖fderiv ℝ (fun y => ((Q.endMetric y)⁻¹) i j) x‖ ≤ C*‖x‖^(-1-Q.selectedEnd.exponent) := by
  obtain ⟨R,hR,hBox⟩ := Q.norm_original_far_selected_chart_supply
  have AF : AFFalloff Q.selectedEnd.R₀ Q.selectedEnd.exponent Q.endMetric Q.endSecond := Q.selectedEnd.af
  obtain ⟨C,hC,hAF⟩ := original_AFFalloff_one_coefficient AF
  refine ⟨R,hR,36*C,by positivity,?_⟩
  intro x hx i j
  let p := Q.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm Q p R
  obtain ⟨hO,hxO,hRad,hChart,hDet,hClose⟩ := hBox x hx
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans (lt_of_le_of_lt (le_trans (le_max_right Q.R 1) hR) hx)
  have hReg (a b : Ix3) : ContDiffOn ℝ ∞ (fun y => Q.endMetric y a b) O :=
    fun y hy => (Q.norm_actual_original_endMetric_contDiffAt_top p (hRad y hy) (hChart y hy) a b).contDiffWithinAt
  have hRegI : ContDiffOn ℝ ∞ (fun y => ((Q.endMetric y)⁻¹) i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O Q.endMetric hReg (fun y hy => (hDet y hy).ne_zero) i j
  have hInv := norm_original_cut_metric_inverse_uniform (Q.endMetric x) hClose
  have hAFH := (hAF x (lt_trans Q.beyond_original_radius (hRad x hxO)) hx0).1
  let w : ℝ := ‖x‖^(-1-Q.selectedEnd.exponent)
  have hw : 0 ≤ w := Real.rpow_nonneg hx0.le _
  have hBase (a b : Ix3) : ‖fderiv ℝ (fun y => Q.endMetric y a b) x‖ ≤ C*w := by
    have hDiff := ((hReg a b).contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
    have hWord := hAFH a b 1 (by decide)
    change ‖iteratedFDeriv ℝ 1 (fun y => Q.endMetric y a b - (if a=b then 1 else 0)) x‖ ≤ _ at hWord
    rw [norm_iteratedFDeriv_one,(hDiff.hasFDerivAt.sub_const _).fderiv] at hWord
    simpa only [Nat.cast_one,show -Q.selectedEnd.exponent-1 = -1-Q.selectedEnd.exponent by ring,w] using hWord
  refine ⟨hRegI.contDiffAt (hO.mem_nhds hxO),hInv i j,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs]
  have hI := norm_original_far_derivative_inverse_price Q.endMetric O hO hReg hDet x v hxO i j
    (C*w*‖v‖) hInv (fun a b => by
      rw [←Real.norm_eq_abs]
      exact ((fderiv ℝ (fun y => Q.endMetric y a b) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hBase a b) (norm_nonneg _)))
  simpa only [mul_assoc,w] using hI

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_cut_inverse_ordinary_first_price