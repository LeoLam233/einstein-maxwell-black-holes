import TOD2_WEDGE_ACTUAL_CONTINUED_GAP_LIP_READBACK_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => E × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)

/-- The original one-sided strict gap derivative survives the
actual smooth first-jet extension to the real lip. -/
theorem horizon_corner_same_written_normal_gap_margin_at_lip
    (A : Set X) (x : X) (hx : x ∈ closure A)
    (u v : X → J) (f g : X → ℝ) (κ : ℝ)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hReadU : ∀ y ∈ A, u y = normOriginalWedgeFirstJet f y)
    (hReadV : ∀ y ∈ A, v y = normOriginalWedgeFirstJet g y)
    (hMargin : ∀ y ∈ A, κ ≤ fderiv ℝ f y (0,1)-fderiv ℝ g y (0,1)) :
    κ ≤ (u x).2 (0,1)-(v x).2 (0,1) := by
  let _ : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  let f₀ := fun y : X => (u y).2 (0,1)-(v y).2 (0,1)
  have hcont : ContinuousAt f₀ x :=
    (hu.snd.clm_apply continuousAt_const).sub (hv.snd.clm_apply continuousAt_const)
  have hT : Tendsto f₀ (𝓝[A] x) (𝓝 (f₀ x)) := hcont.continuousWithinAt
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with y hy
  change κ ≤ (u y).2 (0,1)-(v y).2 (0,1)
  rw [hReadU y hy,hReadV y hy]
  exact hMargin y hy

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_written_normal_gap_margin_at_lip
