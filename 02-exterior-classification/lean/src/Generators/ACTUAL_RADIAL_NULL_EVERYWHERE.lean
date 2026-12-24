import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_INTERVAL_ENERGY
import TOD6_HORIZON_GENERATOR_ACTUAL_REAL_NORMAL_RADIAL_ARC_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The whole physical normal radial curve is null, not just its
initial state or one chosen final comparison arc. -/
theorem ClassificationInput.original_normal_radial_null_everywhere
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    (q : ℝ → GeodesicState) {R : ℝ} (hR : 0 ≤ R)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc (-R) R))
    (hN : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0) :
    ∀ t ∈ Icc (-R) R, chartB (coordTensor H.g p) (q t).1 (q t).2 (q t).2 = 0 := by
  intro t ht
  have hG := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p ho
  exact (hq.energy_eq_on_original_interval hG ht ⟨neg_nonpos.mpr hR,hR⟩).trans hN

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normal_radial_null_everywhere