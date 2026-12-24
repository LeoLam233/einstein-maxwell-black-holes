import TOD6_HORIZON_LORENTZ_GRAM_FOUR_R2
import TOD6_ACTUAL_WRITTEN_BILINEAR_FILTER

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizonForgetBilinear (G : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v := (G v).toLinearMap
  map_add' v w := by
    ext x
    change G (v+w) x = G v x + G w x
    rw [map_add,add_apply]
  map_smul' c v := by
    ext x
    change G (c • v) x = c • G v x
    rw [map_smul,smul_apply]

/-- Actual bilinear frame evaluation is jointly continuous in
metric, pivot, and seed. -/
def HorizonFrameJointAt
    (G : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) : Prop :=
  ∀ {e v : X → E}, ContinuousAt e x → ContinuousAt v x →
    ContinuousAt (fun y => G y (e y) (v y)) x

theorem horizon_frame_pair_continuousAt
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {e v : X → E} {x : X}
    (hG : HorizonFrameJointAt G x) (he : ContinuousAt e x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => G y (e y) (v y)) x := hG he hv

theorem horizonLorentzRemove_continuousAt
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {e v : X → E} {x : X}
    (hG : HorizonFrameJointAt G x) (he : ContinuousAt e x) (hv : ContinuousAt v x)
    (h0 : G x (e x) (e x) ≠ 0) :
    ContinuousAt (fun y => horizonLorentzRemove (horizonForgetBilinear (G y)) (e y) (v y)) x := by
  have hNum := horizon_frame_pair_continuousAt hG he hv
  have hDen := horizon_frame_pair_continuousAt hG he he
  exact hv.sub ((hNum.div hDen h0).smul he)

theorem horizonLorentzNormalize_continuousAt
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {v : X → E} {x : X}
    (hG : HorizonFrameJointAt G x) (hv : ContinuousAt v x) (h0 : G x (v x) (v x) ≠ 0) :
    ContinuousAt (fun y => horizonLorentzNormalize (horizonForgetBilinear (G y)) (v y)) x := by
  have h := horizon_frame_pair_continuousAt hG hv hv
  have h' := h.abs.sqrt
  have hh : Real.sqrt |G x (v x) (v x)| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr h0)).ne'
  exact (h'.inv₀ hh).smul hv

end
end EMClassification
#print axioms EMClassification.horizonLorentzRemove_continuousAt
#print axioms EMClassification.horizonLorentzNormalize_continuousAt
