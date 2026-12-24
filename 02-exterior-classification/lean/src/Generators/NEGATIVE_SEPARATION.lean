import GEODESIC_ACTUAL_NORMAL_GAUSS_R2
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_generator_negative_separation_near_null
    (f : ℝ → ℝ) (c : ℝ) (h0 : f 0 = 0) (hd : HasDerivAt f c 0) (hc : c ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ t ∈ U, f t < 0 := by
  by_contra! h
  have hm : IsLocalMin f 0 := by
    filter_upwards [hU] with t ht
    rw [h0]
    exact h t ht
  have hz : fderiv ℝ f 0 = 0 := hm.fderiv_eq_zero
  have hd0 : deriv f 0 = 0 := by
    simp [deriv,hz]
  exact hc (hd.deriv.symm.trans hd0)

end
end EMClassification
#print axioms EMClassification.horizon_generator_negative_separation_near_null
