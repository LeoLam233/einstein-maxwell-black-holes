import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_HORIZON_GENERATOR_ACTUAL_MIXED_RICCI_R3

open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem horizon_affine_mixed_ricci_conjugate
    (G G' : Cov2) (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hΓ : DifferentiableAt ℝ (chartGamma G) (z₀+L x))
    (hΓ' : DifferentiableAt ℝ (chartGamma G') x)
    (hSame : ∀ᶠ y in 𝓝 x, ∀ u v,
      L (chartGamma G' y u v) = chartGamma G (z₀+L y) (L u) (L v))
    (k v : SpaceTimeModel) :
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => v j) =
      (fun i => L k i) ⬝ᵥ (Matrix.of (ricci G (z₀+L x)) *ᵥ fun j => L v j) := by
  rw [← chartR_full_trace G' x hΓ' v k,← chartR_full_trace G (z₀+L x) hΓ (L v) (L k)]
  exact horizon_affine_axisTrace_conjugate _ _ L
    (fun a => horizon_affine_curvature_of_same_connection_germ G G' z₀ x L hΓ hΓ' hSame a v k)

theorem ClassificationInput.actual_horizon_affine_mixed_Ricci_zero
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) (k v t : SpaceTimeModel) :
    let z := z₀+L x
    let G' := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    chartB G' x k t ≠ 0 → chartB G' x k v = 0 →
    (∀ w, chartB G' x k w = 0 → chartB (coordTensor H.F p) z (L k) (L w) = 0) →
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => v j) = 0 := by
  dsimp only
  intro ht hv hF
  let G := coordTensor H.g p
  let G' := nullFluxBoxMetric G z₀ L
  let z := z₀+L x
  have h₀ := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hx
  have h₁ := H.actual_horizon_affine_connection_and_jet p z₀ L hx
  have hSame : ∀ᶠ y in 𝓝 x, ∀ u v,
      L (chartGamma G' y u v) = chartGamma G (z₀+L y) (L u) (L v) := by
    have ho : IsOpen ((fun y => z₀+L y) ⁻¹' (extChartAt STModel p).target) :=
      (isOpen_extChartAt_target p).preimage (continuous_const.add L.continuous)
    filter_upwards [ho.eventually_mem hx] with y hy
    exact horizon_affine_metric_connection_slots G z₀ y L (coordTensor_symm H.g H.lorentz p)
      (chartB_symm H.g H.lorentz p (z₀+L y))
      (actualMetricJetAt H.g H.g_smooth p _ hy)
      (actualWritten_lorentz_det_negative H.g H.lorentz p hy)
      (H.actual_horizon_affine_connection_and_jet p z₀ L hy).2
  rw [horizon_affine_mixed_ricci_conjugate G G' z₀ x L h₀.Γ h₁.1.Γ hSame]
  apply H.actual_horizon_mixed_Ricci_zero p hx (L k) (L v) (L t)
  · exact fun he => ht ((nullFluxBoxMetric_bilinear _ _ _ _ _ _).trans he)
  · exact (nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hv
  · intro w hw
    have hS : L (L.symm w) = w := L.apply_symm_apply w
    have hN : chartB G' x k (L.symm w) = 0 := by
      rw [nullFluxBoxMetric_bilinear,hS]
      exact hw
    simpa only [hS] using hF (L.symm w) hN

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_mixed_Ricci_zero
