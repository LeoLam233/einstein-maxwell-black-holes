import integration_tod3.SpinActualPeriodCellPoincare

/-! A true L² approximation passes every original L² test. This
will transfer the pointwise smooth chain rule to the same
original chart distribution; no extra derivative of the source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_strongL2_pairing_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ→X→ℝ) (q ψ : X→ℝ)
    (hu : ∀ n,MemLp (u n) 2 μ) (hq : MemLp q 2 μ) (hψ : MemLp ψ 2 μ)
    (lim : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,ψ x*u n x ∂μ) atTop (𝓝 (∫ x,ψ x*q x ∂μ)) := by
  let U : ℕ→Lp ℝ 2 μ := fun n=>(hu n).toLp (u n)
  let Q : Lp ℝ 2 μ := hq.toLp q
  let P : Lp ℝ 2 μ := hψ.toLp ψ
  have H (n : ℕ) : ‖U n-Q‖^2=∫ x,(u n x-q x)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) Q,MemLp.coeFn_toLp (hu n),MemLp.coeFn_toLp hq]
      with x h a b
    change U n x=u n x at a
    change Q x=q x at b
    rw [h]
    change inner ℝ (U n x-Q x) (U n x-Q x)=(u n x-q x)^2
    rw [a,b,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hn : Tendsto (fun n=>‖U n-Q‖) atTop (𝓝 0) := by
    have L := Real.continuous_sqrt.continuousAt.tendsto.comp lim
    change Tendsto (fun n=>Real.sqrt (∫ x,(u n x-q x)^2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) at L
    have E : (fun n=>Real.sqrt (∫ x,(u n x-q x)^2 ∂μ))=(fun n=>‖U n-Q‖) := by
      funext n
      rw [←H n,Real.sqrt_sq (norm_nonneg _)]
    rwa [E,Real.sqrt_zero] at L
  have UL : Tendsto U atTop (𝓝 Q) := tendsto_iff_norm_sub_tendsto_zero.mpr hn
  have A (n : ℕ) : inner ℝ (U n) P=∫ x,ψ x*u n x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hu n),MemLp.coeFn_toLp hψ] with x a b
    change U n x=u n x at a
    change P x=ψ x at b
    rw [a,b,Real.inner_apply,mul_comm]
  have B : inner ℝ Q P=∫ x,ψ x*q x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hq,MemLp.coeFn_toLp hψ] with x a b
    change Q x=q x at a
    change P x=ψ x at b
    rw [a,b,Real.inner_apply,mul_comm]
  have c : Continuous (fun w : Lp ℝ 2 μ=>inner ℝ w P) := continuous_id.inner continuous_const
  have E := c.continuousAt.tendsto.comp UL
  change Tendsto (fun n=>inner ℝ (U n) P) atTop (𝓝 (inner ℝ Q P)) at E
  simpa only [A,B] using E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_strongL2_pairing_limit
