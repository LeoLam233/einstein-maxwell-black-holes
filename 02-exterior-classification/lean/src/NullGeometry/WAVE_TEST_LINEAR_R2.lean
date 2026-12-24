import NULL_AREA_GRADIENT_CONTDIFF_R2
import NULL_AREA_DIVERGENCE_FINITE_PARTITION_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Pointwise linearity of the true chart gradient, with the
metric inverse read identically for the two tests. -/
theorem nullArea_chartGradient_add (G : Cov2) {f g : SpaceTimeModel → ℝ}
    {x : SpaceTimeModel} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartGradient G (fun y => f y + g y) x = chartGradient G f x + chartGradient G g x := by
  ext i
  change (∑ j, (G x)⁻¹ i j * chartPartial (fun y => f y + g y) x j) =
    (∑ j, (G x)⁻¹ i j * chartPartial f x j) + (∑ j, (G x)⁻¹ i j * chartPartial g x j)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : chartPartial (fun y => f y + g y) x j = chartPartial f x j + chartPartial g x j := by
    unfold chartPartial
    change fderiv ℝ (f+g) x (eAxis j) = _
    rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
    rfl
  rw [h,mul_add]

theorem nullArea_chartGradient_const_mul (G : Cov2) {f : SpaceTimeModel → ℝ}
    {x : SpaceTimeModel} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    chartGradient G (fun y => c * f y) x = c • chartGradient G f x := by
  ext i
  change (∑ j, (G x)⁻¹ i j * chartPartial (fun y => c * f y) x j) =
    c * (∑ j, (G x)⁻¹ i j * chartPartial f x j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : chartPartial (fun y => c * f y) x j = c * chartPartial f x j := by
    unfold chartPartial
    rw [(hf.hasFDerivAt.const_mul c).fderiv]
    rfl
  rw [h]
  ring

theorem nullArea_chartDivergence_const_smul (G : Cov2) {V : SpaceTimeModel → SpaceTimeModel}
    {x : SpaceTimeModel} (hV : DifferentiableAt ℝ V x) (c : ℝ) :
    chartVectorDivergence G (fun y => c • V y) x = c * chartVectorDivergence G V x := by
  unfold chartVectorDivergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp : chartPartial (fun y => (c • V y) i) x i =
      c * chartPartial (fun y => V y i) x i := by
    have hi : DifferentiableAt ℝ (fun y => V y i) x :=
      (axisRead i).differentiableAt.comp x hV
    change fderiv ℝ (fun y => c * V y i) x (eAxis i) =
      c * fderiv ℝ (fun y => V y i) x (eAxis i)
    rw [(hi.hasFDerivAt.const_mul c).fderiv]
    rfl
  rw [hp,mul_add,Finset.mul_sum]
  apply congrArg (fun s : ℝ => c * chartPartial (fun y => V y i) x i + s)
  apply Finset.sum_congr rfl
  intro j _
  change _ * (c * V x j) = c * (_ * V x j)
  ring

end
end EMClassification
#print axioms EMClassification.nullArea_chartGradient_add
#print axioms EMClassification.nullArea_chartGradient_const_mul
#print axioms EMClassification.nullArea_chartDivergence_const_smul
