import NULL_AREA_ACTUAL_VOLUME_RECHART_R5

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- The genuine metric isometry identity at one chart point gives its
unsigned density Jacobian law. This also covers written stationary
translations and affine Lorentz-box coordinate changes. -/
theorem chartVolume_writtenIsometry {G G' : Cov2} {f : SpaceTimeModel → SpaceTimeModel}
    {z : SpaceTimeModel} (h : WrittenIsometryAt G G' f z) :
    chartVolumeDensity G z =
      |(fderiv ℝ f z).det| * chartVolumeDensity G' (f z) := by
  let L := fderiv ℝ f z
  have hm : G z = (fluxTransferMatrix L).transpose * G' (f z) * fluxTransferMatrix L := by
    ext i j
    rw [fluxTransferMatrix_pair,← chartB_axes G z i j]
    exact (h.pair (eAxis i) (eAxis j)).symm
  unfold chartVolumeDensity
  rw [hm,chartVolume_pullback,fluxTransferMatrix_det]

end
end EMClassification
#print axioms EMClassification.chartVolume_writtenIsometry
