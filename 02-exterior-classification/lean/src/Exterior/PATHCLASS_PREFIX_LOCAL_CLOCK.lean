import DOC_PATHCLASS_ACTUAL_PREFIX_LEGS
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
namespace EMClassification

/-- An actual signed affine clock between a fixed parameter and a
nearby parameter stays entirely in any chosen open parameter visit.
This works at the closed interval ends and in both time directions. -/
theorem actualUnitIntervalAffineLeg_eventually_mapsTo
    (O : Set unitInterval) (hO : IsOpen O) (t : unitInterval) (ht : t ∈ O) :
    ∀ᶠ s in 𝓝 t, ∀ r : unitInterval, actualUnitIntervalAffineLeg t s r ∈ O := by
  obtain ⟨e,he,heO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds ht)
  filter_upwards [Metric.ball_mem_nhds t he] with s hs
  intro r
  apply heO
  have hs' : |(s : ℝ) - (t : ℝ)| < e := by
    change dist (s : ℝ) (t : ℝ) < e at hs
    simpa only [Real.dist_eq] using hs
  change dist ((1-(r : ℝ))*(t : ℝ)+(r : ℝ)*(s : ℝ)) (t : ℝ) < e
  rw [Real.dist_eq]
  have h : (1-(r : ℝ))*(t : ℝ)+(r : ℝ)*(s : ℝ)-(t : ℝ) =
      (r : ℝ) * ((s : ℝ)-(t : ℝ)) := by ring
  rw [h,abs_mul,abs_of_nonneg r.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) r.property.2).trans_lt hs'

end EMClassification

#print axioms EMClassification.actualUnitIntervalAffineLeg_eventually_mapsTo
