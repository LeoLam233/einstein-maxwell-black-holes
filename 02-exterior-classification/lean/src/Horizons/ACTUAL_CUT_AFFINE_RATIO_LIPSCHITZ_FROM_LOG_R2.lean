import TOD6_HORIZON_ACTUAL_WRITTEN_LOG_COMPACT_LIPSCHITZ

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

/-- The original affine ratio is not an independently assumed
regular time change. It is the fixed dual evaluation of the
same physical logarithm along the actual rough curve. -/
theorem actual_cut_affine_ratio_lipschitz_from_original_log
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r) {r : ℝ} (hr : r < B.r)
    (c : ℝ → SpaceTimeModel) (I : Set ℝ) (K : NNReal)
    (hC : LipschitzOnWith K c I) (hIn : MapsTo c I (closedBall z r))
    (L : SpaceTimeModel →L[ℝ] ℝ) (v : SpaceTimeModel) (hv : L v ≠ 0) :
    let ρ := fun s => L (B.log x (c s)) / L v
    (∃ C : NNReal, LipschitzOnWith C ρ I) ∧
      ∀ s a : ℝ, B.log x (c s) = a • v → ρ s = a := by
  dsimp only
  let E := (L v)⁻¹ • L
  obtain ⟨N,hN⟩ := B.log_terminal_lipschitz_closed_ball hx hr
  have hLip : LipschitzWith ‖E‖₊ E := E.lipschitzWith
  have hLip' := hLip.comp_lipschitzOnWith (hN.comp hC hIn)
  refine ⟨⟨‖E‖₊*(N*K),?_⟩,?_⟩
  · have hEq : (⇑E ∘ B.log x ∘ c) = fun s => L (B.log x (c s)) / L v := by
      funext s
      change E (B.log x (c s)) = _
      rw [show E (B.log x (c s)) = (L v)⁻¹ * L (B.log x (c s)) by rfl]
      rw [div_eq_mul_inv,mul_comm]
    rwa [hEq] at hLip'
  · intro s a inner
    rw [inner,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hv]

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.actual_cut_affine_ratio_lipschitz_from_original_log
