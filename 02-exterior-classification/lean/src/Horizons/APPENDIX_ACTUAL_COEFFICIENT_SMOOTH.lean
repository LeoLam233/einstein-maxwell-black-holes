import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2
import TOD6_HORIZON_ACTUAL_CHART_VOLUME_SMOOTH
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2

open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_actual_coefficient_smooth
    (G : Cov2) {O : Set SpaceTimeModel}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hDet : ∀ x ∈ O, (G x).det < 0) :
    let Y := fun Q : SpaceModel × ℝ => fluxBoxFrame 1 (by norm_num) (Q.2,Q.1)
    (∀ i j, ContDiffOn ℝ ∞ (fun Q : SpaceModel × ℝ => horizonPhysicalGraphA G Q.1 i Q.2 j)
      (Y ⁻¹' O)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun Q : SpaceModel × ℝ => horizonPhysicalGraphC G Q.1 i Q.2)
      (Y ⁻¹' O)) := by
  dsimp only
  let Y := fun Q : SpaceModel × ℝ => fluxBoxFrame 1 (by norm_num) (Q.2,Q.1)
  have hY : ContDiff ℝ ∞ Y :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  have hMap : MapsTo Y (Y ⁻¹' O) O := fun _ hx => hx
  have hInv := actualMatrix_inverse_coefficient_contDiffOn O G hG (fun x hx => (hDet x hx).ne)
  have hρ := horizon_chartVolume_smooth_on_Lorentz_domain G hG hDet
  constructor
  · intro i j
    exact ((hρ.mul (hInv j.succ i.succ)).comp hY.contDiffOn hMap)
  · intro i
    exact ((hρ.mul (hInv 0 i.succ)).neg.comp hY.contDiffOn hMap)

end
end EMClassification
#print axioms EMClassification.horizon_appendix_actual_coefficient_smooth
