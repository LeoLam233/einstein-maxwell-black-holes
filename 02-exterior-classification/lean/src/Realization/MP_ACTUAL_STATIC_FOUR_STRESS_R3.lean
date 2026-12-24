import TOD2_REALIZATION_MP_ACTUAL_NATIVE_MODEL_SLOTS_R3
import TOD2_REALIZATION_MP_ACTUAL_CONFORMAL_RICCI_CORE_R4

/-! Complete physical Maxwell stress of the same MP fields.
The log-normalized electric slots here are exactly
F_{0i}=H^{-2}∂ᵢH=H^{-1}∂ᵢlog H. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4150000

@[local simp] theorem norm_MP_stress4_cases_1 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (1:Fin 4)=f 0 := rfl
@[local simp] theorem norm_MP_stress4_cases_2 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (2:Fin 4)=f 1 := rfl
@[local simp] theorem norm_MP_stress4_cases_3 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (3:Fin 4)=f 2 := rfl

def mpStaticLogElectricFaraday (H:ℝ) (u:MPIndex→ℝ) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases 0 (fun i:MPIndex=>H⁻¹*u i))
    (fun i:MPIndex=>Fin.cases (-H⁻¹*u i) 0)

theorem norm_MP_static_actual_log_electric_matches_Native
    (H:ℝ) (d:MPIndex→ℝ) :
    mpStaticNativeFaraday H d=mpStaticLogElectricFaraday H (fun i=>d i/H) := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
    simp [mpStaticNativeFaraday,mpStaticGradientTwo,mpStaticLogElectricFaraday,Matrix.smul_apply,div_eq_mul_inv,
      pow_two,mul_comm,mul_left_comm]
 

theorem norm_MP_static_full_EM_stress_exact
    (H:ℝ) (h:H≠0) (u:MPIndex→ℝ) (x:SpaceTimeModel) (i j:Ix4) :
    2*emStress (fun _=>mpStaticNativeMetric H) (fun _=>mpStaticLogElectricFaraday H u) x i j=
      Fin.cases (Fin.cases ((H⁻¹)^4*(∑k:MPIndex,(u k)^2)) 0 j)
        (fun i:MPIndex=>Fin.cases 0
          (fun j=> -2*u i*u j+mpStaticDelta i j*(∑k:MPIndex,(u k)^2)) j) i := by
  have I := norm_MP_static_metric_inverse H h
  unfold emStress raiseTwo
  simp only [I]
  fin_cases i <;> fin_cases j <;>
    norm_num [mpStaticNativeMetric,mpStaticNativeInverse,mpStaticLogElectricFaraday,
      Matrix.diagonal_apply,mpStaticDelta,Fin.sum_univ_succ]
  all_goals field_simp [h] <;> ring

end
end EMClassification
#print axioms EMClassification.norm_MP_static_actual_log_electric_matches_Native
#print axioms EMClassification.norm_MP_static_full_EM_stress_exact
