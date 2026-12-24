import NULL_AREA_ACTUAL_AREA_PROJECTION_R4
import NULL_AREA_CENTER_FUTURE_VERTICAL_R2
import TOD6_AFFINE_METRIC_SMOOTH
import NULL_AREA_AC_SMOOTH_FACTORS_R2
import NULL_AREA_AC_GERM_BEAM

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
set_option maxHeartbeats 900000

/-- The physical area on every positive closed-ray time, including
a focal cut, is the absolute value of a regular signed germ. -/
theorem actualBeam_area_positive_germ {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t r s : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) r)
    (hs₀ : 0 < s) (hsr : s ≤ r) :
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := fun u => canonicalPositionGram H R t u ((extChartAt LabelPlaneModel a).symm z) (W 0) (W 1)
    ∃ J : ℝ → ℝ, ContDiffAt ℝ 1 J s ∧
      (fun u => Real.sqrt (D u)) =ᶠ[𝓝[uIcc 0 r] s] (fun u => ‖J u‖) := by
  let A := (extChartAt LabelPlaneModel a).symm z
  let X := fun u => H.sphereRayEndpoint R t (u,A)
  have hrs : 0 < r := hs₀.trans_le hsr
  have hsad : H.admittedRay x₀ hR t A s := admittedRay_down hs had hs₀ hsr
  let p := X s
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,O,hO,hp,hSource,hFuture⟩ := nullArea_center_future_vertical H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction p
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let c := fun u : ℝ => rayParameterFrame (u,z)
  let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let D := fun u => canonicalPositionGram H R t u A (W 0) (W 1)
  let κ := fun d => chartB G (P d) (eAxis 0)
    (fderiv ℝ P d ((EuclideanSpace.basisFun (Fin 3) ℝ) 0))
  let F := nullAreaGraphProjection ∘ P
  have hX : ContinuousAt X s := by
    obtain ⟨q,Q,hQ,hEq⟩ := sphereRayEndpoint_label_germ (b:=(s,z)) hs a hz hsad
    let e' := extChartAt STModel q
    let y := fun b : ℝ × LabelPlane => e'.symm (Q b)
    have hy : ContinuousAt y (s,z) :=
      ((continuousOn_extChartAt_symm q).continuousAt
        ((isOpen_extChartAt_target q).mem_nhds hEq.self_of_nhds.1)).comp (f:=Q) hQ.continuousAt
    have hc0 : ContinuousAt (fun u : ℝ => (u,z)) s := continuousAt_id.prodMk continuousAt_const
    apply (hy.comp (f:=fun u : ℝ => (u,z)) hc0).congr_of_eventuallyEq
    filter_upwards [hc0.eventually hEq] with u hu
    exact hu.2
  have hq : X s ∈ e.source := hSource hp
  have hc : ContDiffAt ℝ 1 c s :=
    rayParameterFrame.contDiff.contDiffAt.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hsym : rayParameterFrame.symm (c s) = (s,z) := rayParameterFrame.symm_apply_apply _
  have hP : ContDiffAt ℝ (1+1) P (c s) :=
    H.actualBeamBoxWrite_smooth hs a p z₀ L (by rw [hsym]; exact hz)
      (by rw [hsym]; exact hsad) (by rw [hsym]; exact hq)
  have hF : ContDiffAt ℝ (1+1) F (c s) := nullAreaGraphProjection.contDiff.contDiffAt.comp _ hP
  have hAt : z₀+L (P (c s)) ∈ e.target := by
    change z₀+L (L.symm (e (H.sphereRayEndpoint R t ((rayParameterFrame.symm (c s)).1,
      (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm (c s)).2))-z₀)) ∈ _
    rw [hsym,L.apply_symm_apply]
    rw [show ∀ y : SpaceTimeModel, z₀+(y-z₀)=y from fun y => by abel]
    exact e.map_source hq
  have hWdet : (fluxTransferMatrix L.toContinuousLinearMap).det ≠ 0 := by
    rw [fluxTransferMatrix_det]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hd : (G (P (c s))).det < 0 := lorentzMetric_det_negative _ _
    (actualWritten_lorentz_det_negative H.g H.lorentz p hAt) hWdet
  have hG := nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z₀ (P (c s)) L hAt
  have hρ := nullArea_volumeFactor_contDiffAt G hd hG
  have hκ : ContDiffAt ℝ 1 κ (c s) :=
    nullArea_verticalPair_contDiffAt G hG hP ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
  have hAtS := H.actualBeamBox_areaProjection hs a hz p z₀ L hsad hq (hFuture _ hp)
  have hκ₀ : 0 < κ (c s) := hAtS.1
  dsimp only
  have hP₁ : ContDiffAt ℝ 1 P (c s) := hP.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)
  have hρ' : ContDiffAt ℝ 1 (chartVolumeDensity G ∘ P) (c s) := hρ.comp _ hP₁
  refine nullArea_rayAC_germ_of_beam c hc hF hρ' hκ hκ₀ ?_
  filter_upwards [nhdsWithin_le_nhds (hX.eventually (hO.eventually_mem hp)),
    nhdsWithin_le_nhds (Ioi_mem_nhds hs₀), self_mem_nhdsWithin] with u hu hu₀ hur
  have hr' : u ≤ r := (uIcc_of_le hrs.le ▸ hur).2
  have had' := admittedRay_down hs had hu₀ hr'
  have hh := H.actualBeamBox_areaProjection hs a hz p z₀ L had' (hSource hu) (hFuture _ hu)
  exact ⟨Real.sqrt_nonneg _,hh.1,hh.2⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeam_area_positive_germ
