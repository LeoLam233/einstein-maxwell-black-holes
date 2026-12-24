import TOD2_NORM_LIFT_IVP_R2

/-! Exact L¹ bound for the time-Volterra differential of the
physical transverse height. This is the uniform n+1 Newton
denominator in the same angular parameter equation, not a
supremum control that grows with the endpoint. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 3200000
abbrev HeightPath := C(Time,ℝ)

def timeIntegralBudget (a : HeightPath) : ℝ :=
  ∫s in (0:ℝ)..1, ‖a (ParallelIVP.clamp s)‖

def heightPrimitive (a v : HeightPath) (t : ℝ) : ℝ :=
  ∫s in 0..t,a (ParallelIVP.clamp s)*v (ParallelIVP.clamp s)

theorem heightPrimitive_derivative (a v : HeightPath) (t : ℝ) :
    HasDerivAt (heightPrimitive a v) (a (ParallelIVP.clamp t)*v (ParallelIVP.clamp t)) t := by
  have C := (a.continuous.comp ParallelIVP.clamp_continuous).mul
    (v.continuous.comp ParallelIVP.clamp_continuous)
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 t)
    (C.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) C.continuousAt

theorem heightPrimitive_integrated_bound (a v : HeightPath) (t : Time) :
    ‖heightPrimitive a v t.val‖≤timeIntegralBudget a*‖v‖ := by
  let b := fun s : ℝ=>‖a (ParallelIVP.clamp s)‖
  have bc : Continuous b := (a.continuous.comp ParallelIVP.clamp_continuous).norm
  have bv : IntervalIntegrable (fun s=>b s*‖v‖) volume 0 t.val :=
    (bc.mul continuous_const).intervalIntegrable _ _
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun s=>a (ParallelIVP.clamp s)*v (ParallelIVP.clamp s)) t.property.1
    (Eventually.of_forall fun s _=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)) bv
  rw [intervalIntegral.integral_mul_const] at H
  have Q : (∫s in (0:ℝ)..t.val,b s)≤timeIntegralBudget a :=
    intervalIntegral.integral_mono_interval (μ:=volume) le_rfl t.property.1 t.property.2
      (Eventually.of_forall (fun _=>norm_nonneg _)) (bc.intervalIntegrable _ _)
  exact H.trans (mul_le_mul_of_nonneg_right Q (norm_nonneg _))

def heightVolterraLinear (a : HeightPath) : HeightPath→ₗ[ℝ]HeightPath where
  toFun v := ⟨fun t=>heightPrimitive a v t.val,
    (continuous_iff_continuousAt.mpr (fun t=>(heightPrimitive_derivative a v t).continuousAt)).comp
      continuous_subtype_val⟩
  map_add' v w := by
    ext t
    have c₀ := (a.continuous.comp ParallelIVP.clamp_continuous).mul (v.continuous.comp ParallelIVP.clamp_continuous)
    have c₁ := (a.continuous.comp ParallelIVP.clamp_continuous).mul (w.continuous.comp ParallelIVP.clamp_continuous)
    change heightPrimitive a (v+w) t.val=heightPrimitive a v t.val+heightPrimitive a w t.val
    unfold heightPrimitive
    simp only [ContinuousMap.add_apply,mul_add]
    exact intervalIntegral.integral_add (c₀.intervalIntegrable _ _) (c₁.intervalIntegrable _ _)
  map_smul' r v := by
    ext t
    change heightPrimitive a (r • v) t.val=r*heightPrimitive a v t.val
    unfold heightPrimitive
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [show ∀u z:ℝ,u*(r*z)=r*(u*z) from fun u z=>by ring]
    exact intervalIntegral.integral_const_mul r _

theorem timeIntegralBudget_nonnegative (a : HeightPath) : 0≤timeIntegralBudget a :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>norm_nonneg _)

def heightVolterra (a : HeightPath) : HeightPath→L[ℝ]HeightPath :=
  (heightVolterraLinear a).mkContinuous (timeIntegralBudget a) (fun v=>
    (ContinuousMap.norm_le _ (mul_nonneg (timeIntegralBudget_nonnegative a) (norm_nonneg _))).mpr
      (fun t=>heightPrimitive_integrated_bound a v t))

theorem heightVolterra_integral_operator_norm (a : HeightPath) :
    ‖heightVolterra a‖≤timeIntegralBudget a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (timeIntegralBudget_nonnegative a)
  intro v
  exact (ContinuousMap.norm_le _ (mul_nonneg (timeIntegralBudget_nonnegative a) (norm_nonneg _))).mpr
    (fun t=>heightPrimitive_integrated_bound a v t)

noncomputable def heightVolterraJacobianInverse (a : HeightPath) (h : timeIntegralBudget a<1) :
    HeightPath ≃L[ℝ] HeightPath :=
  GeodesicPath.oneSubVolterra (heightVolterra a) ((heightVolterra_integral_operator_norm a).trans_lt h)

theorem heightVolterraJacobian_exact (a : HeightPath) (h : timeIntegralBudget a<1) (v : HeightPath) :
    heightVolterraJacobianInverse a h v=v-heightVolterra a v := rfl

theorem height_actual_variation_bound (a g v : HeightPath)
    (small : timeIntegralBudget a≤1/2)
    (linearEq : v=heightVolterra a v+heightVolterra g (1:HeightPath)) :
    ‖v‖≤2*timeIntegralBudget g := by
  have normg : ‖heightVolterra g (1:HeightPath)‖≤timeIntegralBudget g := by
    apply (ContinuousMap.norm_le _ (timeIntegralBudget_nonnegative g)).mpr
    intro t
    change ‖heightPrimitive g (1:HeightPath) t.val‖≤_
    have P := heightPrimitive_integrated_bound g (1:HeightPath) t
    have H : ‖(1:HeightPath)‖≤1 :=
      (ContinuousMap.norm_le _ (by norm_num)).mpr (fun t=>by simp)
    exact P.trans ((mul_le_mul_of_nonneg_left H (timeIntegralBudget_nonnegative g)).trans_eq (mul_one _))
  have ra := (heightVolterra a).le_opNorm v
  have qa := mul_le_mul_of_nonneg_right ((heightVolterra_integral_operator_norm a).trans small) (norm_nonneg v)
  have M := norm_add_le (heightVolterra a v) (heightVolterra g (1:HeightPath))
  rw [←linearEq] at M
  linarith only [M,ra,qa,normg]

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.heightVolterra_integral_operator_norm
#print axioms EMClassification.RadialLiftIVP.heightVolterraJacobian_exact
#print axioms EMClassification.RadialLiftIVP.height_actual_variation_bound
