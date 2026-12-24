import NULL_AREA_WAVE_ISOMETRY
import TOD6_WAVE_TEST_LINEAR_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_chartDivergence_congr_germ (G : Cov2)
    {V W : SpaceTimeModel → SpaceTimeModel} {x : SpaceTimeModel}
    (h : V =ᶠ[𝓝 x] W) : chartVectorDivergence G V x = chartVectorDivergence G W x := by
  have hv : V x = W x := h.eq_of_nhds
  have he (i : Ix4) : (fun y => V y i) =ᶠ[𝓝 x] (fun y => W y i) :=
    h.mono (fun y hy => congrArg (axisRead i) hy)
  unfold chartVectorDivergence
  apply Finset.sum_congr rfl
  intro i _
  rw [chartPartial,chartPartial,(he i).fderiv_eq,hv]

theorem nullArea_chartWave_add (G : Cov2) {f g : SpaceTimeModel → ℝ} {x : SpaceTimeModel}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y)
    (hf : DifferentiableAt ℝ (chartGradient G f) x)
    (hg : DifferentiableAt ℝ (chartGradient G g) x) :
    nullAreaChartWave G (fun y => f y + g y) x =
      nullAreaChartWave G f x + nullAreaChartWave G g x := by
  have he : chartGradient G (fun y => f y+g y) =ᶠ[𝓝 x]
      (fun y => chartGradient G f y + chartGradient G g y) :=
    h.mono (fun _ h => nullArea_chartGradient_add G h.1 h.2)
  unfold nullAreaChartWave
  rw [nullArea_chartDivergence_congr_germ G he,nullArea_chartDivergence_add G hf hg]

theorem nullArea_chartWave_const_mul (G : Cov2) {f : SpaceTimeModel → ℝ} {x : SpaceTimeModel}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf : DifferentiableAt ℝ (chartGradient G f) x) (c : ℝ) :
    nullAreaChartWave G (fun y => c * f y) x = c * nullAreaChartWave G f x := by
  have he : chartGradient G (fun y => c*f y) =ᶠ[𝓝 x]
      (fun y => c • chartGradient G f y) :=
    h.mono (fun _ h => nullArea_chartGradient_const_mul G h c)
  unfold nullAreaChartWave
  rw [nullArea_chartDivergence_congr_germ G he,nullArea_chartDivergence_const_smul G hf c]

end
end EMClassification
#print axioms EMClassification.nullArea_chartDivergence_congr_germ
#print axioms EMClassification.nullArea_chartWave_add
#print axioms EMClassification.nullArea_chartWave_const_mul
