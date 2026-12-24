import TOD2_REALIZATION_MP_ACTUAL_MAXWELL_DENSITY_R3

/-! The coordinate blocks entering the strict harmonic
Maxwell computation are exactly the original MPCenters
metric and two-form, including the signed time slot. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2600000

def mpActualCartesianNativeSlot (a : Fin 4) : ℝ×Spatial :=
  Fin.cases ((1:ℝ),(0:Spatial)) (fun i=>((0:ℝ),mpPhysicalAxis i)) a

namespace MPCenters
variable {k : ℕ}

theorem actualMP_native_axis_gradient_is_original (P : MPCenters k) (x : P.Exterior) (i : Fin 3) :
    P.actualMPAmbientAxisGradient x.val i=P.dH x (mpPhysicalAxis i) :=
  (P.actualMPAmbientAxisGradient_reads_true_first x i).unique
    (P.actualMPAmbientH_true_line_first x (mpPhysicalAxis i))

theorem actualMP_native_model_metric_slot (P : MPCenters k) (τ : ℝ) (x : P.Exterior) (i j : Fin 4) :
    mpStaticNativeMetric (P.actualMPAmbientH x.val) i j=
      P.metric (τ,x) (mpActualCartesianNativeSlot i) (mpActualCartesianNativeSlot j) := by
  rw [P.actualMPAmbientH_is_original_H x]
  have realInv : (P.H x)^(-2:ℤ)=((P.H x)^2)⁻¹ := by simp
  have diag (a b:Fin 3) : spatialDot (mpPhysicalAxis a) (mpPhysicalAxis b)=
      if a=b then (1:ℝ) else 0 := by
    rw [norm_MP_physical_axis_component]
    simp [mpPhysicalAxis,Pi.single_apply,eq_comm]
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp only [mpStaticNativeMetric,metric,mpActualCartesianNativeSlot,realInv,Matrix.diagonal_apply,
      Fin.cases_zero,Fin.cases_succ,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
      ite_true,ite_false,mul_zero,mul_one,zero_add,Fin.succ_inj,diag]
  all_goals simp [spatialDot]

theorem actualMP_native_model_Maxwell_slot (P : MPCenters k) (x : P.Exterior) (i j : Fin 4) :
    mpStaticNativeFaraday (P.actualMPAmbientH x.val) (P.actualMPAmbientAxisGradient x.val) i j=
      P.maxwell x (mpActualCartesianNativeSlot i) (mpActualCartesianNativeSlot j) := by
  rw [P.actualMPAmbientH_is_original_H x]
  have realInv : (P.H x)^(-2:ℤ)=((P.H x)^2)⁻¹ := by simp
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [mpStaticNativeFaraday,mpStaticGradientTwo,maxwell,mpActualCartesianNativeSlot,realInv,
      P.actualMP_native_axis_gradient_is_original x,Matrix.smul_apply]

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMP_native_model_metric_slot
#print axioms EMClassification.MPCenters.actualMP_native_model_Maxwell_slot
