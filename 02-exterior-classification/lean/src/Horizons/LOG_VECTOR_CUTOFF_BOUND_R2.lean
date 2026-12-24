import TOD6_HORIZON_LOG_COERCIVE_WEAK_INTEGRATED
import Mathlib.Analysis.InnerProductSpace.Basic

open Set Filter Function
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual mixed cutoff term in the logarithmic weak flux has the
two Caccioppoli contributions, and no derivative of the drift. -/
theorem horizon_log_cutoff_flux_bound
    (AD J Dz Dη : E) {η M J₀ : ℝ} (hη : 0 ≤ η)
    (hA : ‖AD‖ ≤ M*‖Dz‖) (hJ : ‖J‖ ≤ J₀) :
    -(inner ℝ (AD+J) ( (2*η) • Dη)) ≤
      2*M*η*‖Dz‖*‖Dη‖ + 2*J₀*η*‖Dη‖ := by
  have h₂ : 0 ≤ 2*η := by positivity
  have hB : ‖AD+J‖ ≤ M*‖Dz‖+J₀ := (norm_add_le AD J).trans (add_le_add hA hJ)
  calc
    -(inner ℝ (AD+J) ( (2*η) • Dη)) ≤ |(inner ℝ (AD+J) ( (2*η) • Dη))| := neg_le_abs _
    _ ≤ ‖AD+J‖*‖(2*η) • Dη‖ := abs_real_inner_le_norm _ _
    _ ≤ (M*‖Dz‖+J₀)*‖(2*η) • Dη‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₂]; ring

/-- Exact pointwise power-test calculation in the same chart. The
elliptic term with DW has the good sign and the remaining drift
factor loses at most p times the original nonnegative weight. -/
theorem horizon_log_power_cutoff_flux_bound
    (AD J Dz DW Dη : E) {η A B t M J₀ : ℝ}
    (hη : 0 ≤ η) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hBA : B ≤ A) (ht : 0 ≤ t)
    (hAd : ‖AD‖ ≤ M*‖Dz‖) (hJ : ‖J‖ ≤ J₀)
    (hW : ‖DW‖ ≤ ‖Dz‖) (hGood : 0 ≤ (inner ℝ (AD) (DW))) :
    -(inner ℝ (AD+J) ( (2*η*A) • Dη+(t*η^2*B) • DW)) ≤
      A*(2*M*η*‖Dz‖*‖Dη‖+2*J₀*η*‖Dη‖+t*J₀*η^2*‖Dz‖) := by
  have hMix := horizon_log_cutoff_flux_bound AD J Dz Dη hη hAd hJ
  have hBase : -(inner ℝ (AD+J) ((2*η*A) • Dη)) ≤
      A*(2*M*η*‖Dz‖*‖Dη‖ + 2*J₀*η*‖Dη‖) := by
    have h := mul_le_mul_of_nonneg_left hMix hA₀
    simp only [real_inner_smul_right] at h ⊢
    convert h using 1
    ring
  have hJpos : 0 ≤ J₀ := (norm_nonneg J).trans hJ
  have hInner : -(inner ℝ (J) (DW)) ≤ J₀*‖Dz‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hJ hW (norm_nonneg _) hJpos))
  have htB : 0 ≤ t*η^2*B := by positivity
  have hJW : -(inner ℝ (AD+J) ((t*η^2*B) • DW)) ≤ A*(t*J₀*η^2*‖Dz‖) := by
    rw [real_inner_smul_right,inner_add_left]
    calc
      _ ≤ (t*η^2*B)*(-(inner ℝ (J) (DW))) := by nlinarith only [mul_nonneg htB hGood]
      _ ≤ (t*η^2*B)*(J₀*‖Dz‖) := mul_le_mul_of_nonneg_left hInner htB
      _ = B*(t*J₀*η^2*‖Dz‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBA (by positivity)
  rw [inner_add_right,neg_add]
  calc
    _ ≤ _ := add_le_add hBase hJW
    _ = _ := by ring

end
end EMClassification
#print axioms EMClassification.horizon_log_cutoff_flux_bound
#print axioms EMClassification.horizon_log_power_cutoff_flux_bound