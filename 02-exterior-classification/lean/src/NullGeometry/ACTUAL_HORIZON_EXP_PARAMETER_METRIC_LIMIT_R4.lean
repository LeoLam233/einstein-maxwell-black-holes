import TOD6_HORIZON_EXP_SCREEN_PARAMETER_CLM_R3
import TOD6_ACTUAL_HORIZON_EXP_SLOT_LIMIT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Limit of the full written pullback tensor for one convergent
frame family. The factor of inverse boost is introduced separately
by exact parameter equivariance, not by continuity of growing maps. -/
theorem actual_horizon_exp_screen_parameter_metric_limit
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    {w K U V : ℕ → SpaceTimeModel} {w₀ K₀ U₀ V₀ : SpaceTimeModel}
    (hw : Tendsto w atTop (𝓝 w₀))
    (hK : Tendsto K atTop (𝓝 K₀)) (hU : Tendsto U atTop (𝓝 U₀))
    (hV : Tendsto V atTop (𝓝 V₀))
    (x : SpaceModel)
    (hDom : ∀ᶠ n in atTop, (w n,horizonScreenParameterCLM (K n) (U n) (V n) x) ∈ A.domain)
    (h₀ : (w₀,horizonScreenParameterCLM K₀ U₀ V₀ x) ∈ A.domain) :
    let G := coordTensor H.g p
    let W := fun n y => A.exp (w n,horizonScreenParameterCLM (K n) (U n) (V n) y)
    let W₀ := fun y => A.exp (w₀,horizonScreenParameterCLM K₀ U₀ V₀ y)
    ∀ a b, Tendsto (fun n => immersionMetric G (W n) x a b) atTop
      (𝓝 (immersionMetric G W₀ x a b)) := by
  dsimp only
  intro a b
  let P := fun n => horizonScreenParameterCLM (K n) (U n) (V n)
  let P₀ := horizonScreenParameterCLM K₀ U₀ V₀
  have hP (y : SpaceModel) : Tendsto (fun n => P n y) atTop (𝓝 (P₀ y)) := by
    simp only [P,P₀,horizonScreenParameterCLM_read]
    have h (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    exact (((h (y 0)).smul hK).add ((h (y 1)).smul hU)).add ((h (y 2)).smul hV)
  have hZero : Tendsto (fun _ : ℕ => (0 : SpaceTimeModel)) atTop (𝓝 0) :=
    tendsto_const_nhds
  have hh := H.actual_horizon_exp_pullback_slot_limit p A hO
    (hw.prodMk_nhds (hP x)) h₀
    (hZero.prodMk_nhds (hP a)) (hZero.prodMk_nhds (hP b))
  unfold immersionMetric
  rw [horizon_actual_exp_parameter_derivative A w₀ K₀ U₀ V₀ x h₀ a,
    horizon_actual_exp_parameter_derivative A w₀ K₀ U₀ V₀ x h₀ b]
  apply hh.congr'
  filter_upwards [hDom] with n hn
  rw [horizon_actual_exp_parameter_derivative A (w n) (K n) (U n) (V n) x hn a,
    horizon_actual_exp_parameter_derivative A (w n) (K n) (U n) (V n) x hn b]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_exp_screen_parameter_metric_limit

