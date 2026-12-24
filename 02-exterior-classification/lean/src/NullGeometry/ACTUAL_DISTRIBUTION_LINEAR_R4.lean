import TOD6_WAVE_CHART_LINEAR
import TOD6_ACTUAL_WAVE_INTEGRABLE_R3
import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaWave_add {f g : M → ℝ}
    (hf : ContMDiff STModel 𝓘(ℝ) ∞ f) (hg : ContMDiff STModel 𝓘(ℝ) ∞ g) (p : M) :
    H.actualNullAreaWave (fun x => f x+g x) p =
      H.actualNullAreaWave f p + H.actualNullAreaWave g p := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  have hz : e p ∈ e.target := mem_extChartAt_target p
  have hj : MetricJetAt G (e p) := actualMetricJetAt H.g H.g_smooth p (e p) hz
  have hd : (G (e p)).det ≠ 0 := actualWrittenMetric_det_ne_zero H.g H.lorentz p (e p) hz
  have hc (w : M → ℝ) (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) : DifferentiableAt ℝ
      (chartGradient G (w ∘ e.symm)) (e p) :=
    nullArea_chartGradient_differentiableAt G hj hd (nullArea_actualTestWrite_smooth hw p hz)
  exact nullArea_chartWave_add G ((isOpen_extChartAt_target p).eventually_mem hz |>.mono
    (fun _ hy => ⟨(nullArea_actualTestWrite_smooth hf p hy).differentiableAt (by decide),
      (nullArea_actualTestWrite_smooth hg p hy).differentiableAt (by decide)⟩))
    (hc f hf) (hc g hg)

theorem actualNullAreaWave_const_mul {f : M → ℝ}
    (hf : ContMDiff STModel 𝓘(ℝ) ∞ f) (c : ℝ) (p : M) :
    H.actualNullAreaWave (fun x => c*f x) p = c*H.actualNullAreaWave f p := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  have hz : e p ∈ e.target := mem_extChartAt_target p
  have hj : MetricJetAt G (e p) := actualMetricJetAt H.g H.g_smooth p (e p) hz
  have hd : (G (e p)).det ≠ 0 := actualWrittenMetric_det_ne_zero H.g H.lorentz p (e p) hz
  exact nullArea_chartWave_const_mul G ((isOpen_extChartAt_target p).eventually_mem hz |>.mono
    (fun _ hy => (nullArea_actualTestWrite_smooth hf p hy).differentiableAt (by decide)))
    (nullArea_chartGradient_differentiableAt G hj hd (nullArea_actualTestWrite_smooth hf p hz)) c

variable [MeasurableSpace M] [BorelSpace M]

theorem actualNullAreaDistribution_add (Q : Set M) {f g : M → ℝ}
    (hf : ContMDiff STModel 𝓘(ℝ) ∞ f) (hg : ContMDiff STModel 𝓘(ℝ) ∞ g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    H.actualNullAreaDistribution Q (fun x => f x+g x) =
      H.actualNullAreaDistribution Q f + H.actualNullAreaDistribution Q g := by
  unfold actualNullAreaDistribution
  rw [funext (H.actualNullAreaWave_add hf hg)]
  exact integral_add (H.actualNullAreaWave_integrable hf hfK).integrableOn
    (H.actualNullAreaWave_integrable hg hgK).integrableOn

theorem actualNullAreaDistribution_const_mul (Q : Set M) {f : M → ℝ}
    (hf : ContMDiff STModel 𝓘(ℝ) ∞ f) (c : ℝ) :
    H.actualNullAreaDistribution Q (fun x => c*f x) = c*H.actualNullAreaDistribution Q f := by
  unfold actualNullAreaDistribution
  rw [funext (H.actualNullAreaWave_const_mul hf c),integral_const_mul]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_add
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_const_mul
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_add
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_const_mul
