import NULL_AREA_ACTUAL_BEAM_BOX_WRITE_R2
import NULL_AREA_AFFINE_RAY_TEST_JET
import NULL_AREA_ACTUAL_TEST_WRITE_R2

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
set_option maxHeartbeats 650000
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualBeam_endpoint_continuous_time {x₀ : H.outside} {R : ℝ}
    {hR : H.R < R} {t s : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s) :
    ContinuousAt (fun u : ℝ =>
      H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)) s := by
  obtain ⟨q,Q,hQ,hEq⟩ := sphereRayEndpoint_label_germ (b:=(s,z)) hs a hz had
  let e := extChartAt STModel q
  let Y : ℝ × LabelPlane → M := e.symm ∘ Q
  have hsource : Q (s,z) ∈ e.target := hEq.self_of_nhds.1
  have hY : ContinuousAt Y (s,z) :=
    ((continuousOn_extChartAt_symm q).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds hsource)).comp (f:=Q) hQ.continuousAt
  let c : ℝ → ℝ × LabelPlane := fun u => (u,z)
  have hc : ContinuousAt c s := continuousAt_id.prodMk continuousAt_const
  have hComp := hY.comp (f:=c) hc
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hc.eventually hEq] with u hu
  exact hu.2

theorem actualBeamBox_endpoint_read (R t : ℝ) (a : ActualEndUnitSphere)
    (q : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (s : ℝ) (z : LabelPlane)
    (hq : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) ∈
      (extChartAt STModel q).source) :
    (extChartAt STModel q).symm (z₀+L (H.actualBeamBoxWrite R t a q z₀ L (rayParameterFrame (s,z)))) =
      H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) := by
  let e := extChartAt STModel q
  let X := H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z)
  unfold actualBeamBoxWrite
  rw [rayParameterFrame.symm_apply_apply,L.apply_symm_apply]
  change e.symm (z₀+(e X-z₀)) = X
  rw [show z₀+(e X-z₀)=e X by abel,e.left_inv hq]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeam_endpoint_continuous_time
#print axioms EMClassification.ClassificationInput.actualBeamBox_endpoint_read
