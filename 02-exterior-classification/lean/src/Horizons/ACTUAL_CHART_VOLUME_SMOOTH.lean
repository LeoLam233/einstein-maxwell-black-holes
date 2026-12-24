import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_chartVolume_smooth_on_Lorentz_domain
    (G : Cov2) {O : Set SpaceTimeModel}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) O)
    (hDet : ∀ x ∈ O, (G x).det < 0) :
    ContDiffOn ℝ ∞ (chartVolumeDensity G) O := by
  have hNeg := (actualMatrix_det_contDiffOn O G hG).neg
  have hS : ContDiffOn ℝ ∞ (fun x => Real.sqrt (-(G x).det)) O :=
    hNeg.sqrt (fun x hx => (neg_pos.mpr (hDet x hx)).ne')
  refine hS.congr ?_
  intro x hx
  unfold chartVolumeDensity
  rw [abs_of_neg (hDet x hx)]

end
end EMClassification
#print axioms EMClassification.horizon_chartVolume_smooth_on_Lorentz_domain
