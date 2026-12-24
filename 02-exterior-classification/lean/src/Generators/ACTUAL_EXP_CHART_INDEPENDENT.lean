import TOD6_ACTUAL_STATIONARY_EXP
import RAY_ACTUAL_PHASE_RECHART_SMOOTH

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Independence of actual short geodesic solutions under changing
the writing chart: uniqueness is on the original phase bundle, not
an assumed coordinate extension. Both position and terminal velocity
are obtained from the very same physical initial state. -/
theorem actualChartIVP_unit_terminal_same_original_phase (p q : M)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) Op zp)
    (B : ActualChartIVP (coordTensor H.g q) Oq zq)
    (hp : Op ⊆ (extChartAt STModel p).target)
    (hq : Oq ⊆ (extChartAt STModel q).target)
    {u v : GeodesicState} (hu : u ∈ A.domain) (hv : v ∈ B.domain)
    (hInit : phaseOut p u = phaseOut q v) :
    phaseOut p (A.unitArc u 1) = phaseOut q (B.unitArc v 1) := by
  have hL := H.actualChartIVP_unitFlight p A hp hu
  have hR := H.actualChartIVP_unitFlight q B hq hv
  rw [← hInit] at hR
  exact hL.right hR

theorem actualChartIVP_exp_same_original_phase (p q : M)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) Op zp)
    (B : ActualChartIVP (coordTensor H.g q) Oq zq)
    (hp : Op ⊆ (extChartAt STModel p).target)
    (hq : Oq ⊆ (extChartAt STModel q).target)
    {u v : GeodesicState} (hu : u ∈ A.domain) (hv : v ∈ B.domain)
    (hInit : phaseOut p u = phaseOut q v) :
    (extChartAt STModel p).symm (A.exp u) =
      (extChartAt STModel q).symm (B.exp v) := by
  have he := congrArg Prod.fst (H.actualChartIVP_unit_terminal_same_original_phase
    p q A B hp hq hu hv hInit)
  change (extChartAt STModel p).symm (A.unitArc u 1).1 =
    (extChartAt STModel q).symm (B.unitArc v 1).1 at he
  rwa [A.unitArc_one hu,B.unitArc_one hv] at he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualChartIVP_unit_terminal_same_original_phase
#print axioms EMClassification.ClassificationInput.actualChartIVP_exp_same_original_phase