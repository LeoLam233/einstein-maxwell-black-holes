import TOD6_ACTUAL_BEAM_TIME_LOCAL_R3
import NULL_AREA_AFFINE_RAY_TEST_JET
import NULL_AREA_ACTUAL_TEST_WRITE_R2
import TOD6_AFFINE_WRITTEN_ISOMETRY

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
variable (H : ClassificationInput (M:=M) (S:=S))

/-- At a genuine admitted time, the affine written covector pairing
is exactly the derivative of the original scalar test along the
original beam, not the derivative of a chart continuation. -/
theorem actualBeamBox_originalTest_derivative {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t s : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s)
    (hp : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) ∈
      (extChartAt STModel p).source) {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    let e := extChartAt STModel p
    let F := fun y : SpaceTimeModel => z₀+L y
    let P := H.actualBeamBoxWrite R t a p z₀ L
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let ψ := (φ ∘ e.symm) ∘ F
    let c := rayParameterFrame (s,z)
    let k := fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
    HasDerivAt (fun u => φ (H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)))
      (chartB G (P c) k (chartGradient G ψ (P c))) s := by
  let e := extChartAt STModel p
  let F := fun y : SpaceTimeModel => z₀+L y
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let ψ := (φ ∘ e.symm) ∘ F
  let X := fun u : ℝ => H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)
  let c := rayParameterFrame (s,z)
  have hX : ContinuousAt X s := H.actualBeam_endpoint_continuous_time hs a hz had
  have hEvent : ∀ᶠ u in 𝓝 s, X u ∈ e.source :=
    hX.eventually ((isOpen_extChartAt_source p).eventually_mem hp)
  have hEq : X =ᶠ[𝓝 s] (fun u => e.symm (F (P (rayParameterFrame (u,z))))) :=
    hEvent.mono fun u hu => (H.actualBeamBox_endpoint_read R t a p z₀ L u z hu).symm
  have hSymm : rayParameterFrame.symm c = (s,z) := rayParameterFrame.symm_apply_apply _
  have hP : DifferentiableAt ℝ P c :=
    (H.actualBeamBoxWrite_smooth hs a p z₀ L (by rw [hSymm]; exact hz)
      (by rw [hSymm]; exact had) (by rw [hSymm]; exact hp)).differentiableAt (by decide)
  have hT : F (P c) ∈ e.target := by
    have h : F (P c) = e (X s) := by
      change z₀+L (L.symm (e (H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,
        (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2))-z₀)) = _
      rw [hSymm,L.apply_symm_apply]
      change z₀+(e (X s)-z₀) = _
      abel
    rw [h]
    exact e.map_source hp
  have hF : ContDiffAt ℝ (1+1) F (P c) := contDiffAt_const.add L.contDiff.contDiffAt
  have hψ : DifferentiableAt ℝ ψ (P c) :=
    ((nullArea_actualTestWrite_smooth hφ p hT).comp _ hF).differentiableAt (by decide)
  have hd : IsUnit (G (P c)).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hT)).ne
  exact (nullArea_affine_rayTest_derivative G P ψ s z hP hψ hd).congr_of_eventuallyEq
    (hEq.mono fun u hu => congrArg φ hu)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_originalTest_derivative
