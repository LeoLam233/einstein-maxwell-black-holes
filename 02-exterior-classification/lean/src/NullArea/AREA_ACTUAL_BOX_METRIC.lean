import NULL_AREA_ACTUAL_VOLUME_RECHART_R5
import NULL_AREA_BOX_FRAME_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- The affine graph-box coordinates, when written in the same
four-component Euclidean model as the actual original chart. -/
def nullFluxBoxLinear (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (η : ℝ) (hη : η^2 = 1) :
    SpaceTimeModel ≃L[ℝ] SpaceTimeModel :=
  ((fluxBoxFrame 1 (by norm_num)).symm.trans (fluxBoxFrame η hη)).trans L.symm

theorem nullFluxBoxLinear_apply_frame (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (η : ℝ) (hη : η^2=1) (b : ℝ × SpaceModel) :
    nullFluxBoxLinear L η hη (fluxBoxFrame 1 (by norm_num) b) = L.symm (fluxBoxFrame η hη b) := by
  simp [nullFluxBoxLinear]

def nullFluxBoxMetric (G : Cov2) (z₀ : SpaceTimeModel)
    (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) : Cov2 :=
  fun z => (fluxTransferMatrix P.toContinuousLinearMap).transpose *
    G (z₀+P z) * fluxTransferMatrix P.toContinuousLinearMap

theorem nullFluxBoxMetric_pair (G : Cov2) (z₀ : SpaceTimeModel)
    (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel) (i j : Ix4) :
    nullFluxBoxMetric G z₀ P z i j =
      chartB G (z₀+P z) (P (eAxis i)) (P (eAxis j)) :=
  fluxTransferMatrix_pair G (z₀+P z) P.toContinuousLinearMap i j

theorem nullFluxBoxMetric_volume (G : Cov2) (z₀ z : SpaceTimeModel)
    (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    chartVolumeDensity (nullFluxBoxMetric G z₀ P) z =
      |P.toContinuousLinearMap.det| * chartVolumeDensity G (z₀+P z) := by
  unfold chartVolumeDensity nullFluxBoxMetric
  rw [chartVolume_pullback,fluxTransferMatrix_det]

end
end EMClassification
#print axioms EMClassification.nullFluxBoxLinear_apply_frame
#print axioms EMClassification.nullFluxBoxMetric_pair
#print axioms EMClassification.nullFluxBoxMetric_volume
