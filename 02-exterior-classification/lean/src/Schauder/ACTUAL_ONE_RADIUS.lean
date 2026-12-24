import TOD4_SCHAUDER_ACTUAL_HOLDER_CUTOFF_R3

/-! Choose one genuine positive normalization radius before all
points in the cutoff box. The same r pays the original physical
buffer, Hölder contraction, and the full matrix L² contraction. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_choose_one_Schauder_radius
    (α D E R M : ℝ) (hα : 0<α) (_hD : 0≤D) (_hE : 0≤E)
    (hR : 0<R) (_hM : 0≤M) :
    ∃ r : ℝ,0<r ∧ r≤1 ∧ 2*r*M<R ∧ 18*D*(E*r^α)<1 ∧ 9*(E*r^α)^2<1 := by
  have rp : Tendsto (fun r : ℝ=>E*r^α) (𝓝 0) (𝓝 0) := by
    have H : ContinuousAt (fun r : ℝ=>r^α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
    simpa only [Real.zero_rpow hα.ne',mul_zero] using H.tendsto.const_mul E
  have A : ∀ᶠ r : ℝ in 𝓝 0, r<1 := Iio_mem_nhds zero_lt_one
  have B : ∀ᶠ r : ℝ in 𝓝 0, 2*r*M<R := by
    have C : ContinuousAt (fun r : ℝ=>2*r*M) 0 :=
      (continuous_const.mul continuous_id |>.mul continuous_const).continuousAt
    have Q : Tendsto (fun r : ℝ=>2*r*M) (𝓝 0) (𝓝 0) := by simpa only [mul_zero,zero_mul] using C.tendsto
    exact Q (Iio_mem_nhds hR)
  have C : ∀ᶠ r : ℝ in 𝓝 0,18*D*(E*r^α)<1 := by
    have N := rp.const_mul (18*D)
    rw [mul_zero] at N
    exact N (Iio_mem_nhds zero_lt_one)
  have F : ∀ᶠ r : ℝ in 𝓝 0,9*(E*r^α)^2<1 := by
    have N := (rp.pow 2).const_mul 9
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at N
    exact N (Iio_mem_nhds zero_lt_one)
  have Q := A.and (B.and (C.and F))
  rcases Metric.eventually_nhds_iff.mp Q with ⟨ε,hε,K⟩
  let r := ε/2
  have hr : 0<r := half_pos hε
  have D' : dist r 0<ε := by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact half_lt_self hε
  have h := K D'
  refine ⟨r,hr,h.1.le,h.2.1,h.2.2.1,h.2.2.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_choose_one_Schauder_radius
