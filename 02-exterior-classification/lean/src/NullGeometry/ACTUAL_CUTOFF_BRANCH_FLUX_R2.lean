import TOD6_ACTUAL_BEAM_SLOT_DATA
import TOD6_ACTUAL_AFFINE_TEST_DERIVATIVE
import TOD6_AFFINE_GRAPH_POINT_FLUX

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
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

/-- The physical projected Jacobian times the signed graph
conormal gives exactly the original cutoff times the normalized
ray area, area density of its starting label, and test derivative. -/
theorem actualBeamBox_cutoff_branch_flux {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t s : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s)
    (hp : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) ∈
      (extChartAt STModel p).source)
    (hv : let y := H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z)
      FutureTimelike H.g H.timeDirection y (chartBackward p y (L (eAxis 0))))
    {w φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (b : SpaceModel → ℝ) (E : OpenPartialHomeomorph SpaceModel SpaceModel)
    (he : (E : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L)
    (hc : rayParameterFrame (s,z) ∈ E.source)
    (hr : (fderiv ℝ (nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L)
          (rayParameterFrame (s,z))).det ≠ 0)
    (hb : let u := H.actualBeamBoxWrite R t a p z₀ L (rayParameterFrame (s,z))
      b (nullAreaGraphProjection u) = u 0) :
    let e := extChartAt STModel p
    let F := fun y : SpaceTimeModel => z₀+L y
    let P := H.actualBeamBoxWrite R t a p z₀ L
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let X := e.symm ∘ F
    let W := (F ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
    let c := rayParameterFrame (s,z)
    let J := fluxBoxFrame 1 (by norm_num)
    let Xb := fun x : SpaceModel => J (b x,x)
    let D := fun u => canonicalPositionGram H R t u ((extChartAt LabelPlaneModel a).symm z)
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
    let ray := fun u => H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)
    |(fderiv ℝ (nullAreaGraphProjection ∘ P) c).det| *
      nullAreaGraphFluxDensity ((fun y => P y 0) ∘ E.symm) (chartVolumeDensity G ∘ Xb)
        (fun y => J.symm (W (Xb y))) (nullAreaGraphProjection (P c)) =
      w (ray s) * normalizedRayArea D s * H.raySphereDensity (R:=R) a t z * deriv (φ ∘ ray) s := by
  let e := extChartAt STModel p
  let F := fun y : SpaceTimeModel => z₀+L y
  let X := e.symm ∘ F
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let W := (F ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
  let c := rayParameterFrame (s,z)
  let ray := fun u => H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)
  let k := fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
  let D := fun u => canonicalPositionGram H R t u ((extChartAt LabelPlaneModel a).symm z)
    (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
    (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
  obtain ⟨hP,hDet,hSym,hOrth,hκ,hΔ,hD,hD0,hρ⟩ :=
    H.actualBeamBox_admittedSlotData hs a hz p z₀ L had hp hv
  have hEq : X (P c) = ray s := H.actualBeamBox_endpoint_read R t a p z₀ L s z hp
  have hFrame : rayParameterFrame.symm c = (s,z) := rayParameterFrame.symm_apply_apply _
  have hFt : F (P c) ∈ e.target := by
    change z₀+L (L.symm (e (H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,
      (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2))-z₀)) ∈ _
    rw [hFrame,L.apply_symm_apply]
    change z₀+(e (ray s)-z₀) ∈ _
    rw [show ∀ q : SpaceTimeModel, z₀+(q-z₀)=q from fun q => by abel]
    exact e.map_source hp
  have hT := H.actualBeamBox_originalTest_derivative hs a hz p z₀ L had hp hφ
  have hDφ : deriv (φ ∘ ray) s = chartB G (P c) k (chartGradient G (φ ∘ X) (P c)) := hT.deriv
  have hW : W (P c) = w (ray s) • chartGradient G (φ ∘ X) (P c) := by
    change (F ⁻¹' e.target).indicator _ (P c) = _
    have hm : P c ∈ F ⁻¹' e.target := hFt
    rw [indicator_of_mem hm]
    change w (X (P c)) • _ = _
    rw [hEq]
  have hPair : chartB G (P c) k (W (P c)) = w (ray s)*deriv (φ ∘ ray) s := by
    rw [hW,hDφ,chartB_eval,chartB_eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change G (P c) i j * (k i * (w (ray s) * (chartGradient G (φ ∘ X) (P c)) j)) =
      w (ray s) * (G (P c) i j * (k i * (chartGradient G (φ ∘ X) (P c)) j))
    ring
  have hFlux := nullArea_affine_graph_point_flux G P E hP he hc hr hSym hDet D s hD0 W b hb
    hOrth hκ hΔ hD
  dsimp only
  calc
    _ = normalizedRayArea D s * Real.sqrt (D 0) * chartB G (P c) k (W (P c)) := hFlux
    _ = _ := by rw [hPair,hρ]; ring

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_cutoff_branch_flux
