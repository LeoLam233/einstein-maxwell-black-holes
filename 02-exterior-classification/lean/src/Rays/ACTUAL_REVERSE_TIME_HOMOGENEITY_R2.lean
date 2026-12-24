import RAY_ACTUAL_REVERSE_TIME_FLIGHT

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z)

theorem reverseAt_eq_scaledBack (r : ℝ) (v : GeodesicState) :
    A.reverseAt (r,v) =
      geodesicStateScale r⁻¹ (A.back (geodesicStateScale r v)) := by
  unfold reverseAt back
  rw [geodesicStateScale_mul_action,geodesicStateScale_mul_action,mul_neg_one,neg_mul,one_mul]

end ActualChartIVP

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)

theorem reverseAt_target {a : ℝ × GeodesicState} (ha : a ∈ reverseDomain A)
    (hO : O ⊆ (extChartAt STModel p).target) :
    (A.reverseAt a).1 ∈ (extChartAt STModel p).target := by
  obtain ⟨c,hc,h₀,_⟩ := A.reverseAt_arc ha.1 ha.2
  rw [← h₀]
  exact hO (hc 0 (left_mem_Icc.mpr ha.1.le)).1

end ClassificationInput
end
end EMClassification

#print axioms EMClassification.ActualChartIVP.reverseAt_eq_scaledBack
#print axioms EMClassification.ClassificationInput.reverseAt_target

