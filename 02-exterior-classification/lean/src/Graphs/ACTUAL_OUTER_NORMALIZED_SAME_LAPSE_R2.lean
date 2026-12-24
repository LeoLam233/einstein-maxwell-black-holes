import TOD4_GRAPH_ACTUAL_OUTER_FIRST_HEIGHT_LIMIT_R2
import Mathlib.Analysis.Real.Sqrt

/-! The manuscript's annular error may contain a logarithm. These
normalized estimates need neither P₂-r nor the imaginary coefficient
b absolutely bounded. They apply to the very same graph lapse N. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualGraph_outer_normalized_same_lapse
    (P b c Λ m N : ℝ→ℝ)
    (hP : Tendsto (fun r=>P r/r) atTop (𝓝 1))
    (hb : Tendsto (fun r=>b r/r) atTop (𝓝 0))
    (hc : Tendsto (fun r=>(c r)^2/r) atTop (𝓝 0))
    (law : ∀ᶠ r in atTop,0≤Λ r ∧
      (Λ r)^2=(P r)^2+(b r)^2+(c r)^2-1 ∧
      m r=P r+1-(c r)^2/2 ∧ Λ r≤N r ∧ N r≤m r) :
    Tendsto (fun r=>Λ r/r) atTop (𝓝 1) ∧
      Tendsto (fun r=>m r/r) atTop (𝓝 1) ∧
      Tendsto (fun r=>N r/r) atTop (𝓝 1) := by
  have D : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have B : Tendsto (fun r=>((P r/r)^2+(b r/r)^2)+(c r)^2/r*r⁻¹-r⁻¹^2)
      atTop (𝓝 1) := by
    simpa only [one_pow,zero_pow (by norm_num : (2 : ℕ)≠0),zero_mul,add_zero,sub_zero] using
      (((hP.pow 2).add (hb.pow 2)).add (hc.mul D)).sub (D.pow 2)
  have L : Tendsto (fun r=>Λ r/r) atTop (𝓝 1) := by
    have H : Tendsto (fun r=>Real.sqrt (((P r/r)^2+(b r/r)^2)+(c r)^2/r*r⁻¹-r⁻¹^2))
        atTop (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.continuousAt.tendsto.comp B
    rw [Real.sqrt_one] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),law] with r r₁ hr
    have rp : 0<r := zero_lt_one.trans_le r₁
    rw [show ((P r/r)^2+(b r/r)^2)+(c r)^2/r*r⁻¹-r⁻¹^2=(Λ r/r)^2 by
      field_simp [rp.ne']; linarith only [hr.2.1]]
    exact Real.sqrt_sq (div_nonneg hr.1 rp.le)
  have M : Tendsto (fun r=>m r/r) atTop (𝓝 1) := by
    have F : Tendsto (fun r=>P r/r+r⁻¹-((c r)^2/r)/2) atTop (𝓝 1) := by
      simpa only [zero_div,add_zero,sub_zero] using
        (hP.add D).sub (hc.div_const 2)
    apply F.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),law] with r r₁ hr
    rw [hr.2.2.1]
    field_simp [(zero_lt_one.trans_le r₁).ne']
  refine ⟨L,M,tendsto_of_tendsto_of_tendsto_of_le_of_le' L M ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ),law] with r r₁ hr
    exact div_le_div_of_nonneg_right hr.2.2.2.1 (zero_lt_one.trans_le r₁).le
  · filter_upwards [eventually_ge_atTop (1:ℝ),law] with r r₁ hr
    exact div_le_div_of_nonneg_right hr.2.2.2.2 (zero_lt_one.trans_le r₁).le

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_normalized_same_lapse
