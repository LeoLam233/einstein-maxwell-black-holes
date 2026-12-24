import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_JENSEN_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_TEST_AE_READ

/-! Same normalized real mollifier has the global exact Hölder
approximation price needed to recover the classical Hessian from
its continuous weak representative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_normalized_kernel_uniform_Holder
    (φ : ContDiffBump (0:SpaceModel)) (u : SpaceModel→ℝ)
    (i : Integrable u volume) (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (hold : ∀ x y,|u x-u y|≤C*‖x-y‖^α) (x : SpaceModel) :
    |realMollification volume (φ.normed volume) u x-u x|≤C*φ.rOut^α := by
  let K := φ.normed (volume : Measure SpaceModel)
  let ρ := fun y=>K (x-y)
  let a := fun y=>ρ y*u y
  let b := fun y=>K (x-y)*(u y-u x)
  have t := reflected_kernel_test K φ.contDiff_normed φ.hasCompactSupport_normed x
  have aI : Integrable a volume := t.integrable_mul (i.locallyIntegrable.locallyIntegrableOn _)
  have kI : Integrable ρ volume := t.1.continuous.integrable_of_hasCompactSupport t.2.1
  have k₁ : (∫ y,ρ y)=1 :=
    ((actualNewton_reflect_preserves_volume x).integral_comp
      (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding K).trans φ.integral_normed
  have hB : b=(fun y=>a y-u x*ρ y) := by
    funext y
    change ρ y*(u y-u x)=ρ y*u y-u x*ρ y
    ring
  have bI : Integrable b volume := hB.symm ▸ aI.sub (kI.const_mul _)
  have I : (∫ y,b y)=realMollification volume K u x-u x := by
    rw [hB]
    have D : (∫ y,a y-u x*ρ y)=(∫ y,a y)-(∫ y,u x*ρ y) :=
      integral_sub aI (kI.const_mul _)
    rw [D,integral_const_mul,k₁,mul_one]
    rw [realMollification_read]
  rw [←I]
  calc
    _ ≤ ∫ y,|b y| := abs_integral_le_integral_abs
    _ ≤ ∫ y,(C*φ.rOut^α)*ρ y := integral_mono bI.abs (kI.const_mul _) (fun y=>by
      change |K (x-y)*(u y-u x)|≤(C*φ.rOut^α)*K (x-y)
      rw [abs_mul,abs_of_nonneg (φ.nonneg_normed (μ:=volume) _),mul_comm (K (x-y))]
      by_cases h : K (x-y)=0
      · rw [h,mul_zero,mul_zero]
      · have s := subset_tsupport K h
        change x-y∈tsupport (φ.normed volume) at s
        rw [φ.tsupport_normed_eq,mem_closedBall,dist_zero_right,norm_sub_rev] at s
        exact mul_le_mul_of_nonneg_right ((hold y x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) s hα.le) hC)) (φ.nonneg_normed _))
    _ = _ := by rw [integral_const_mul,k₁,mul_one]

theorem actualGraph_shrinking_kernel_uniform_Holder
    (u : SpaceModel→ℝ) (i : Integrable u volume) (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (hold : ∀ x y,|u x-u y|≤C*‖x-y‖^α) :
    TendstoUniformly (fun n=>realMollification volume ((actualGraphShrinkingKernel n).normed volume) u)
      u atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let r := fun n=>(actualGraphShrinkingKernel n).rOut
  have r₀ : Tendsto r atTop (𝓝 0) := actualGraph_shrinking_kernel_limits.1
  have c : ContinuousAt (fun y : ℝ=>y^α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
  have H : Tendsto (fun n=>C*(r n)^α) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.zero_rpow hα.ne',mul_zero] using (c.tendsto.comp r₀).const_mul C
  filter_upwards [H (Iio_mem_nhds hε)] with n hn x
  rw [Real.dist_eq,abs_sub_comm]
  exact (actualGraph_normalized_kernel_uniform_Holder (actualGraphShrinkingKernel n) u i α C hα hC hold x).trans_lt hn

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_kernel_uniform_Holder
#print axioms EMClassification.Tod4.actualGraph_shrinking_kernel_uniform_Holder
