import NULL_AREA_ACTUAL_AFFINE_GRAM_SLOTS_R2
import NULL_AREA_PROJECTED_BEAM_EUCLID_WEIGHT_R3
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
open ActualSphereRay
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The true normalized-screen numerator is a smooth-volume
multiple of the absolute projected determinant at every admitted
positive time, not merely at the noncritical times. -/
theorem actualBeamBox_areaProjection {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t s : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (q : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s)
    (hq : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) ∈
      (extChartAt STModel q).source)
    (hv : let y := H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z)
      FutureTimelike H.g H.timeDirection y (chartBackward q y (L (eAxis 0)))) :
    let c := rayParameterFrame (s,z)
    let P := H.actualBeamBoxWrite R t a q z₀ L
    let G := nullFluxBoxMetric (coordTensor H.g q) z₀ L
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let U := fun i => fderiv ℝ P c (Q i)
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := canonicalPositionGram H R t s ((extChartAt LabelPlaneModel a).symm z) (W 0) (W 1)
    let κ := chartB G (P c) (eAxis 0) (U 0)
    let F := nullAreaGraphProjection ∘ P
    0 < κ ∧ chartVolumeDensity G (P c) * |(fderiv ℝ F c).det| = κ * Real.sqrt D := by
  obtain ⟨E,ht,ha,k,f,hShot⟩ := had
  have hEp : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) =
      H.coverPoint x₀ E.start := by
    have hf := hShot.flight
    rw [← E.end_state] at hf
    rw [← ht,← ha]
    exact congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hf)
  have hq' : H.coverPoint x₀ E.start ∈ (extChartAt STModel q).source := hEp ▸ hq
  have hv' : FutureTimelike H.g H.timeDirection (H.coverPoint x₀ E.start)
      (chartBackward q (H.coverPoint x₀ E.start) (L (eAxis 0))) := by
    rw [← hEp]
    exact hv
  have h := hShot.actualAffineBeam_gram_slots hs a z hz ha.symm q z₀ L hq' hv'
  rw [ht,ha] at h
  rcases h with ⟨hS,hNull,hOrth,hκ,hΔ,hD⟩
  dsimp only
  let c := rayParameterFrame (s,z)
  let P := H.actualBeamBoxWrite R t a q z₀ L
  let G := nullFluxBoxMetric (coordTensor H.g q) z₀ L
  have hb : rayParameterFrame.symm c = (s,z) := rayParameterFrame.symm_apply_apply _
  have hP : ContDiffAt ℝ (1+1) P c :=
    H.actualBeamBoxWrite_smooth hs a q z₀ L (by rw [hb]; exact hz)
      (by rw [hb]; exact ⟨E,ht,ha,k,f,hShot⟩) (by rw [hb]; exact hq)
  have hy : z₀ + L (P c) ∈ (extChartAt STModel q).target := by
    change z₀+L (L.symm (extChartAt STModel q
      (H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,
        (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2))-z₀)) ∈ _
    rw [hb,L.apply_symm_apply]
    rw [show ∀ y : SpaceTimeModel, z₀+(y-z₀)=y from fun y => by abel]
    exact (extChartAt STModel q).map_source hq
  have hd := actualWritten_lorentz_det_negative H.g H.lorentz q hy
  have hW : (fluxTransferMatrix L.toContinuousLinearMap).det ≠ 0 := by
    rw [fluxTransferMatrix_det]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hNeg : (G (P c)).det < 0 := lorentzMetric_det_negative _ _ hd hW
  have hJac := (nullArea_projectedBeam_euclid_weight G P (hP.differentiableAt (by decide))
    hS hNeg hNull (hOrth 0) (hOrth 1) hκ hΔ).1
  refine ⟨hκ,?_⟩
  rw [hD]
  exact hJac

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_areaProjection
