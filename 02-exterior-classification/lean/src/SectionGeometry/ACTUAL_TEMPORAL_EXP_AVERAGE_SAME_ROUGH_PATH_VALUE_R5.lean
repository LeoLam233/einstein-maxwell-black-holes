import TOD4_S1_ACTUAL_TEMPORAL_EXP_JACOBIAN_KERNEL_SMOOTH_R2
import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_TRUE_CHANGE_OF_VARIABLES_R5
import TOD4_S1_ACTUAL_TEMPORAL_ROUGH_VALUE_SMOOTH_KERNEL_R8

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Smooth the old Borel time value by the *original* auxiliary
exponential and its original tangent-space radial density. The
old value is not differentiated at any point. The compact
joint chart contains the entire support of every tangent bump. -/
theorem actualS1_original_exponential_average_of_same_rough_path_is_smooth
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ z,e z=(z.1,Exp z))
    (U V K : Set SpaceTimeModel) (Uo : IsOpen U) (Vo : IsOpen V) (Kc : IsCompact K) (KV : K⊆V)
    (H : U×ˢV⊆e.target)
    (B : ContDiffOn ℝ ∞ (Function.uncurry (actualS1ExpKernelBack e)) (U×ˢV))
    (D : ∀ z∈U×ˢV,(actualS1ExpKernelJacobian (actualS1ExpKernelBack e) z).det≠0)
    (ρ : GeodesicState→ℝ) (ρS : ContDiff ℝ ∞ ρ)
    (support : ∀ x∈U,∀ v∉actualS1ExpKernelBack e x '' K,ρ (x,v)=0)
    (value : SpaceTimeModel→ℝ) (Vmeas : Measurable value)
    (M : ℝ) (V0 : ∀ y,0≤value y) (VM : ∀ y,value y≤M) :
    ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)*value (Exp (x,v))) U := by
  let back := actualS1ExpKernelBack e
  let J := fun x y=>ρ (x,back x y) * |(fderiv ℝ (back x) y).det|
  have Jreg : ContDiffOn ℝ ∞ (Function.uncurry J) (U×ˢV) :=
    actualS1_exp_kernel_true_jacobian_weight_is_joint_smooth back U V Uo Vo B D ρ ρS
  have A := actualS1_temporal_same_rough_value_integral_has_smooth_kernel U V K Uo Vo Kc KV
    (volume : Measure SpaceTimeModel) Kc.measure_lt_top value Vmeas M V0 VM J Jreg
  apply A.congr
  intro x X
  have cut : (∫ v in back x '' K,ρ (x,v)*value (Exp (x,v)))=
      ∫ v,ρ (x,v)*value (Exp (x,v)) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards with v V
    rw [support x X v V,zero_mul]
  rw [←cut]
  have d (y : SpaceTimeModel) (Y : y∈K) : DifferentiableAt ℝ (back x) y :=
    (((B.contDiffAt ((Uo.prod Vo).mem_nhds ⟨X,KV Y⟩)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  rw [actualS1_exp_kernel_true_same_change_of_variables_on_compact_chart e Exp E x K Kc.measurableSet
    (fun y Y=>H ⟨X,KV Y⟩) d (fun v=>ρ (x,v)) value]
  apply setIntegral_congr_fun Kc.measurableSet
  intro y _
  change J x y*value y=value y*J x y
  exact mul_comm _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_exponential_average_of_same_rough_path_is_smooth
