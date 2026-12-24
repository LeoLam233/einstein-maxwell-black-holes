import NULL_AREA_GRAPH_FLUX_LINEAR_READ_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The exact inverse-boost parameter compression leaves the
screen coordinates untouched. It is defined on the actual
Euclidean graph-base model used by the IVP. -/
def horizonScreenCompression (c : ℝ) : SpaceModel →L[ℝ] SpaceModel :=
  ContinuousLinearMap.id ℝ SpaceModel +
    (c-1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).smulRight (nullAreaWrittenAxis 0)

theorem horizonScreenCompression_apply_axis (c : ℝ) :
    horizonScreenCompression c (nullAreaWrittenAxis 0) = c • nullAreaWrittenAxis 0 ∧
    horizonScreenCompression c (nullAreaWrittenAxis 1) = nullAreaWrittenAxis 1 ∧
    horizonScreenCompression c (nullAreaWrittenAxis 2) = nullAreaWrittenAxis 2 := by
  unfold horizonScreenCompression
  constructor
  · change nullAreaWrittenAxis 0 + (c-1) • ((1:ℝ) • nullAreaWrittenAxis 0) = _
    rw [one_smul]
    calc
      _ = ((1:ℝ)+(c-1)) • nullAreaWrittenAxis 0 := by rw [add_smul,one_smul]
      _ = _ := by ring_nf
  constructor
  · change nullAreaWrittenAxis 1 + (c-1) • ((0:ℝ) • nullAreaWrittenAxis 0) = _
    rw [zero_smul,smul_zero,add_zero]
  · change nullAreaWrittenAxis 2 + (c-1) • ((0:ℝ) • nullAreaWrittenAxis 0) = _
    rw [zero_smul,smul_zero,add_zero]

theorem horizonScreenCompression_tendsto_zero_axis
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (x : SpaceModel) :
    Tendsto (fun n => horizonScreenCompression (c n) x)
      atTop (𝓝 (horizonScreenCompression 0 x)) := by
  have hMap : Continuous (fun a : ℝ => horizonScreenCompression a x) := by
    change Continuous (fun a : ℝ => x+(a-1) • (x 0 • nullAreaWrittenAxis 0))
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  exact hMap.continuousAt.tendsto.comp hc

end
end EMClassification
#print axioms EMClassification.horizonScreenCompression_apply_axis
#print axioms EMClassification.horizonScreenCompression_tendsto_zero_axis

