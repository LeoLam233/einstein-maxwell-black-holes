import DOC_ACTUAL_FIRST_ARRIVAL_WINDOW
import Mathlib.Tactic.Ring
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The infimum of the real chronological arrival times detects the
chronological side exactly; the endpoint is not assumed attained. -/
theorem other_end_open_upward_arrival_exact_infimum
    (A : Set ℝ) (hne : A.Nonempty) (hbd : BddBelow A) (ho : IsOpen A)
    (hup : ∀ {s t : ℝ}, s ∈ A → s < t → t ∈ A) (t : ℝ) :
    sInf A < t ↔ t ∈ A := by
  constructor
  · intro ht
    obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hne ht
    exact hup hs hst
  · intro ht
    obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
    have hs : t-r/2 ∈ ball t r := by
      rw [Metric.mem_ball,Real.dist_eq]
      rw [show t-r/2-t = -(r/2) by ring,abs_neg,abs_of_pos (half_pos hr)]
      linarith
    exact (csInf_le hbd (hrs hs)).trans_lt (by linarith)

end
end EMClassification
#print axioms EMClassification.other_end_open_upward_arrival_exact_infimum