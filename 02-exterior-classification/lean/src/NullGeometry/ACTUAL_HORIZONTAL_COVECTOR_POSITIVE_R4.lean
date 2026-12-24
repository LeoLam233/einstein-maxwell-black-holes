import TOD6_AFFINE_WRITTEN_ISOMETRY
import TOD6_ACTUAL_HORIZON_AFFINE_CONORMAL_SIGN_R2
import NULL_AREA_GRADIENT_READ

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The actual graph's horizontal principal symbol uses the dual of
the same metric. Positivity follows from the physically timelike
coordinate line, not from spacelikeness of the horizon graph. -/
theorem actual_horizon_affine_horizontal_covector_positive
    (p : M) {O : Set SpaceTimeModel}
    (hO : O ⊆ (extChartAt STModel p).target)
    (z x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hx : z+L x ∈ O)
    (hT : chartB (coordTensor H.g p) (z+L x) (L (eAxis 0)) (L (eAxis 0)) < 0)
    (ell : SpaceTimeModel →L[ℝ] ℝ) (hEll : ell ≠ 0) (hAnn : ell (eAxis 0) = 0) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    let V := chartGradient G ell x
    0 < chartB G x V V := by
  dsimp only
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  let V := chartGradient G ell x
  have hD : IsUnit (G x).det := isUnit_iff_ne_zero.mpr (ne_of_lt
    (nullArea_affineMetric_det_negative _ z x L
      (actualWritten_lorentz_det_negative H.g H.lorentz p (hO hx))))
  have hPair (a : SpaceTimeModel) : chartB G x a V = ell a := by
    rw [chartGradient_pair _ _ _ _ hD,ell.fderiv]
  have hV : V ≠ 0 := by
    intro h0
    apply hEll
    ext a
    have h := (hPair a).symm
    rw [h0,map_zero] at h
    exact h
  have hLV : L V ≠ 0 := fun h => hV (L.injective (h.trans L.map_zero.symm))
  have hCone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction p hO
  by_contra! hneg
  have hA : chartB (coordTensor H.g p) (z+L x) (L V) (L V) ≤ 0 := by
    rwa [← nullFluxBoxMetric_bilinear]
  have hN := hCone.pair_ne_zero hx hLV hA hT
  apply hN
  rw [chartB_symm H.g H.lorentz p (z+L x),← nullFluxBoxMetric_bilinear,hPair,hAnn]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_horizontal_covector_positive