import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

/-- Uniformly positive disjoint projected disks cannot fit into the
same finite-measure plane region, without any regularity of the region itself. -/
theorem other_end_finite_projection_excludes_disjoint_fixed_area_disks
    (μ : Measure Y) (P : Set Y) (A : ℕ → Set Y)
    (hFin : μ P < ∞) (hSub : ∀ n, A n ⊆ P)
    (hMeas : ∀ n, MeasurableSet (A n))
    (hDis : Pairwise (Disjoint on A))
    (c : ℝ≥0∞) (hc : c ≠ 0) (hLo : ∀ n, c ≤ μ (A n)) : False := by
  have hLe : ∞ ≤ μ P := calc
    ∞ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ ≤ ∑' n, μ (A n) := ENNReal.tsum_le_tsum hLo
    _ = μ (⋃ n, A n) := (measure_iUnion hDis hMeas).symm
    _ ≤ μ P := measure_mono (iUnion_subset hSub)
  exact (not_le_of_gt hFin) hLe

end
end EMClassification
#print axioms EMClassification.other_end_finite_projection_excludes_disjoint_fixed_area_disks