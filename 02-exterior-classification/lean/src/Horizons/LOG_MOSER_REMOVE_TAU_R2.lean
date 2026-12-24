import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Removal of the artificial log regularization in the original
supersolution proof. A single common a.e. set works for the
countable chosen scales; no exceptional set depends on the limit. -/
theorem horizon_log_uniform_bound_implies_positive
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℝ) (m C : ℝ) (hm : 0 < m)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) (hτp : ∀ n, 0 < τ n)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hLog : ∀ n, ∀ᵐ x ∂μ, Real.log ((m+τ n)/(v x+τ n)) ≤ C) :
    ∀ᵐ x ∂μ, Real.exp (-C)*m ≤ v x := by
  have hAll : ∀ᵐ x ∂μ, ∀ n, Real.log ((m+τ n)/(v x+τ n)) ≤ C :=
    ae_all_iff.mpr hLog
  filter_upwards [hv,hAll] with x hx hL
  have hPoint (n : ℕ) : Real.exp (-C)*(m+τ n) ≤ v x+τ n := by
    have hP : 0 < v x+τ n := add_pos_of_nonneg_of_pos hx (hτp n)
    have hQ : 0 < m+τ n := add_pos hm (hτp n)
    have h := Real.exp_le_exp.mpr (hL n)
    rw [Real.exp_log (div_pos hQ hP)] at h
    have h' := (div_le_iff₀ hP).mp h
    have h'' := mul_le_mul_of_nonneg_left h' (Real.exp_nonneg (-C))
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h''
    exact h''
  have hLef : Tendsto (fun n => Real.exp (-C)*(m+τ n)) atTop (𝓝 (Real.exp (-C)*m)) := by
    simpa only [add_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.add hτ))
  have hRig : Tendsto (fun n => v x+τ n) atTop (𝓝 (v x)) := by
    simpa only [add_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x))).add hτ)
  exact le_of_tendsto_of_tendsto hLef hRig (Eventually.of_forall hPoint)

end
end EMClassification
#print axioms EMClassification.horizon_log_uniform_bound_implies_positive

