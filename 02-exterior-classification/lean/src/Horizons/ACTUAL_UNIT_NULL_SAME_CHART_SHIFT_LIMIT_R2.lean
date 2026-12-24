import TOD6_HORIZON_ACTUAL_UNIT_AUX_NULL_SPRAY_SMOOTH_R6
import Mathlib.Analysis.ODE.Gronwall

open Set Filter Function Metric
open scoped Topology NNReal
namespace EMClassification
noncomputable section

/-- A segment of the compact direction-bundle limit is a physical
normalized trajectory, not an arbitrary pointwise limit of bases:
we compare the full phase of the same chart spray. -/
theorem horizon_normalized_null_same_chart_shift_tendsto
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (V : Set GeodesicState) (K : ℝ≥0)
    (hLip : LipschitzOnWith K (horizonNullNormalizedField G A) V)
    (c : ℕ → ℝ → GeodesicState) (z : ℝ → GeodesicState)
    {b : ℝ} (t : ℝ) (ht : t ∈ Icc 0 b)
    (hc : ∀ n s, s ∈ Icc 0 b → c n s ∈ V ∧
      HasDerivAt (c n) (horizonNullNormalizedField G A (c n s)) s)
    (hz : ∀ s ∈ Icc 0 b, z s ∈ V ∧
      HasDerivAt z (horizonNullNormalizedField G A (z s)) s)
    (h₀ : Tendsto (fun n => c n 0) atTop (𝓝 (z 0))) :
    Tendsto (fun n => c n t) atTop (𝓝 (z t)) := by
  have hB (n : ℕ) : dist (c n t) (z t) ≤ dist (c n 0) (z 0) * Real.exp (K*t) := by
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => horizonNullNormalizedField G A) (s := fun _ => V)
      (f := c n) (g := z) (a := 0) (b := b) (δ := dist (c n 0) (z 0))
      (fun _ _ => hLip)
      (fun s hs => (hc n s hs).2.continuousAt.continuousWithinAt)
      (fun s hs => (hc n s ⟨hs.1,hs.2.le⟩).2.hasDerivWithinAt)
      (fun s hs => (hc n s ⟨hs.1,hs.2.le⟩).1)
      (fun s hs => (hz s hs).2.continuousAt.continuousWithinAt)
      (fun s hs => (hz s ⟨hs.1,hs.2.le⟩).2.hasDerivWithinAt)
      (fun s hs => (hz s ⟨hs.1,hs.2.le⟩).1) le_rfl t ht
    simpa only [sub_zero] using h
  have hD := (tendsto_iff_dist_tendsto_zero.mp h₀).mul_const (Real.exp (K*t))
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hB
    (by simpa only [zero_mul] using hD))

end
end EMClassification
#print axioms EMClassification.horizon_normalized_null_same_chart_shift_tendsto