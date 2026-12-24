import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MODEL_FOUNDATION_R3

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- For a Lipschitz scalar the derivative of mollification is its
actual a.e. derivative mollified. The translated a.e. differentiability
condition separates the Lebesgue translation argument from this
dominated parametric differentiation step. -/
theorem horizon_mollify_fderiv
    (u κ : SpaceModel → ℝ) {K : NNReal} (hu : LipschitzWith K u)
    (hκ : Integrable κ (volume : Measure SpaceModel)) (x : SpaceModel)
    {M : ℝ} (hM : ∀ y, |u y| ≤ M)
    (hAE : ∀ᵐ y ∂(volume : Measure SpaceModel), DifferentiableAt ℝ u (x-y))
    (hMeas : AEStronglyMeasurable (fun y : SpaceModel => κ y • fderiv ℝ u (x-y)) volume) :
    HasFDerivAt (fun z : SpaceModel => ∫ y : SpaceModel, κ y * u (z-y) ∂(volume : Measure SpaceModel))
      (∫ y : SpaceModel, κ y • fderiv ℝ u (x-y) ∂(volume : Measure SpaceModel)) x := by
  let F := fun z (y : SpaceModel) => κ y * u (z-y)
  let F' := fun y : SpaceModel => κ y • fderiv ℝ u (x-y)
  let b := fun y : SpaceModel => (|κ y|)*(K:ℝ)
  have hFm (z : SpaceModel) : AEStronglyMeasurable (F z) volume :=
    hκ.aestronglyMeasurable.mul
      (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hI : Integrable (F x) (volume : Measure SpaceModel) := by
    apply (hκ.abs.mul_const M).mono' (hFm x)
    apply Eventually.of_forall
    intro y
    change ‖κ y * u (x-y)‖ ≤ |κ y| * M
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hB : Integrable b (volume : Measure SpaceModel) := hκ.abs.mul_const _
  have hLip : ∀ᵐ y ∂(volume : Measure SpaceModel), LipschitzOnWith (Real.nnabs (b y)) (F · y) univ := by
    apply Eventually.of_forall
    intro y
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ z' _
    have hb : 0 ≤ b y := mul_nonneg (abs_nonneg _) K.property
    change dist (κ y * u (z-y)) (κ y * u (z'-y)) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,Real.coe_nnabs,abs_of_nonneg hb]
    change |κ y| * |u (z-y)-u (z'-y)| ≤ (|κ y| * (K:ℝ))*dist z z'
    rw [mul_assoc,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_sub_right] using hu.dist_le_mul (z-y) (z'-y))
      (abs_nonneg _)
  have hD : ∀ᵐ y ∂(volume : Measure SpaceModel), HasFDerivAt (F · y) (F' y) x := by
    filter_upwards [hAE] with y hy
    have h := hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    have hd : HasFDerivAt (fun z : SpaceModel => u (z-y)) (fderiv ℝ u (x-y)) x := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h
    exact hd.const_mul (κ y)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip (s:=univ) (bound:=b) univ_mem
    (Eventually.of_forall hFm) hI hMeas hLip hB hD).2

end
end EMClassification
#print axioms EMClassification.horizon_mollify_fderiv
