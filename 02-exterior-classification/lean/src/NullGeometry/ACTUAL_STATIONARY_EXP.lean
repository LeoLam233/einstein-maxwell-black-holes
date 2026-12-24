import TOD6_ACTUAL_STATIONARY_FLIGHT
import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualChartIVP_unitFlight (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) {u : GeodesicState} (hu : u ∈ A.domain) :
    H.Flight 1 (phaseOut p u) (phaseOut p (A.unitArc u 1)) := by
  refine ⟨zero_le_one,phaseOut p ∘ A.unitArc u,?_,rfl,?_⟩
  · change phaseOut p (A.unitArc u 0) = phaseOut p u
    rw [A.unitArc_zero]
  · intro r hr
    have ht : r ∈ Icc (-1:ℝ) 1 := ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hr.1,hr.2⟩
    have hh := A.unitArc_true hu r ht
    exact H.geoAt_out (hO hh.1) hh.2

/-- Exact physical exponential equivariance at the source and
target for the actual stationary isometry. Only the two local
exponential domains are required; the transported source curve
need not be assumed to stay in the target chart. -/
theorem actualChartIVP_stationary_exp (t : ℝ) (p q : M)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) Op zp)
    (B : ActualChartIVP (coordTensor H.g q) Oq zq)
    (hp : Op ⊆ (extChartAt STModel p).target)
    (hq : Oq ⊆ (extChartAt STModel q).target)
    {u v : GeodesicState} (hu : u ∈ A.domain) (hv : v ∈ B.domain)
    (hInit : phaseOut q v = H.stationaryPhase t (phaseOut p u)) :
    H.flow.eval t ((extChartAt STModel p).symm (A.exp u)) =
      (extChartAt STModel q).symm (B.exp v) := by
  have hL := H.stationaryPhase_flight t (H.actualChartIVP_unitFlight p A hp hu)
  have hR := H.actualChartIVP_unitFlight q B hq hv
  rw [hInit] at hR
  have he := hL.right hR
  have h := congrArg Prod.fst he
  change H.flow.eval t ((extChartAt STModel p).symm (A.unitArc u 1).1) =
    (extChartAt STModel q).symm (B.unitArc v 1).1 at h
  rwa [A.unitArc_one hu,B.unitArc_one hv] at h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualChartIVP_unitFlight
#print axioms EMClassification.ClassificationInput.actualChartIVP_stationary_exp
