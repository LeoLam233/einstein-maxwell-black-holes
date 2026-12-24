import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_UNIQUE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizonGeneratorNullTransverse
    (B : ChartBilinear) (k X Y t : SpaceTimeModel) : SpaceTimeModel :=
  let W := (B k t)⁻¹ • t
  let n := W-B X W • X-B Y W • Y
  horizonGeneratorNullTransverseCorrection B k n

theorem horizon_generator_null_transverse_smooth
    (B : E → ChartBilinear) (k X Y t : E → SpaceTimeModel) {x : E}
    (hB : ContDiffAt ℝ ∞ B x) (hk : ContDiffAt ℝ ∞ k x)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x) (ht : ContDiffAt ℝ ∞ t x)
    (hD : B x (k x) (t x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => horizonGeneratorNullTransverse (B y) (k y) (X y) (Y y) (t y)) x := by
  let W := fun y => (B y (k y) (t y))⁻¹ • t y
  have hW : ContDiffAt ℝ ∞ W x := (((hB.clm_apply hk).clm_apply ht).inv hD).smul ht
  let n := fun y => W y-B y (X y) (W y) • X y-B y (Y y) (W y) • Y y
  have hn : ContDiffAt ℝ ∞ n x :=
    (hW.sub (((hB.clm_apply hX).clm_apply hW).smul hX)).sub
      (((hB.clm_apply hY).clm_apply hW).smul hY)
  exact hn.sub ((((hB.clm_apply hn).clm_apply hn).div (contDiffAt_const (c:=(2:ℝ)))
    (by norm_num)).smul hk)

end
end EMClassification
#print axioms EMClassification.horizon_generator_null_transverse_smooth
