import integration_tod3.RecoveryActualTrueProductFromSamePairedRotation
import integration_tod3.RecoveryActualForwardOriginalStaticSliceContractionsSupplyTheEntirePremodelPair

/-! In a physical section chart the scalar first law has just THREE
independent spatial rows. These suffice to identify the whole
zero-shift two-form with dN wedge dτ, regardless of a possible time
component in the written representative of the normal electric
covector. Its time component cancels antisymmetrically. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance StationaryRicci PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem actual_recovery_three_actual_electric_gradient_axes_identify_the_entire_native_Maxwell_wedge
    (F:Cov2) (x:SpaceTimeModel) (N:ℝ) (E:(Ix4→ℝ)→ℝ) (j:SpaceTimeModel→L[ℝ]ℝ)
    (electric:∀v w,frameTwoEval (F x) v w= -N*(v 0*E w-w 0*E v))
    (spatial:∀a:Ix3,j (eAxis a.succ)=N*E (frameUnit a.succ))
    (v w:SpaceTimeModel) :
    chartB F x v w=j v*w 0-j w*v 0 := by
  let t:=axisRead 0
  let W:ChartBilinear:=j.smulRight t-t.smulRight j
  let c:=j (eAxis 0)-N*E (frameUnit 0)
  have e0 (i:Ix4) : (frameUnit i) 0=(eAxis i) 0:=by simp [frameUnit,Pi.single_apply,eAxis,eq_comm]
  have grad (i:Ix4) : j (eAxis i)=N*E (frameUnit i)+c*(eAxis i) 0:=by
    refine Fin.cases ?_ (fun a=>?_) i
    · change j (eAxis 0)=N*E (frameUnit 0)+c*(eAxis 0) 0
      rw [show (eAxis 0) 0=(1:ℝ) by simp [eAxis],mul_one];dsimp [c];ring
    · rw [show (eAxis a.succ) 0=(0:ℝ) by simp [eAxis,Ne.symm (Fin.succ_ne_zero a)],mul_zero,add_zero,spatial]
  have vals (i k:Ix4) : F x i k=W (eAxis i) (eAxis k):=by
    rw [←frameTwoEval_axes (F x) i k,electric,e0,e0]
    change _=j (eAxis i)*(eAxis k) 0-(eAxis i) 0*j (eAxis k)
    rw [grad i,grad k];ring
  exact (norm_chartB_eq_bilinear_from_same_axes F x v w W vals).trans (by change j v*w 0-v 0*j w=j v*w 0-j w*v 0;ring)

theorem actual_recovery_same_zero_shift_metric_and_normal_electric_field_give_the_forward_horizontal_slots
    (G F:Cov2) (x:SpaceTimeModel) (N:ℝ) (h:SpinRealMatrix) (j:SpaceTimeModel→L[ℝ]ℝ) (E:(Ix4→ℝ)→ℝ)
    (zeroShift:∀v w:SpaceTimeModel,chartB G x v w= -N^2*v 0*w 0+
      endMatrixPair h (restActualGraphProjection v) (restActualGraphProjection w))
    (electric:∀v w,frameTwoEval (F x) v w= -N*(v 0*E w-w 0*E v))
    (spatial:∀a:Ix3,j (eAxis a.succ)=N*E (frameUnit a.succ)) :
    actualRecoveryForwardStaticSlots N h (eAxis 0) (axisRead 0).toLinearMap j.toLinearMap restActualGraphProjection.toLinearMap
      (actualRecoveryRealTwoLegs (chartB G x)) (actualRecoveryRealTwoLegs (chartB F x)) := by
  have b (v w:SpaceTimeModel) := actual_recovery_three_actual_electric_gradient_axes_identify_the_entire_native_Maxwell_wedge F x N E j electric spatial v w
  have tm:(eAxis 0) 0=(1:ℝ):=by simp [eAxis]
  have x0:=rest_actual_graph_projection_axis0
  have z₁ (v:SpaceModel) : endMatrixPair h 0 v=0:=by simp [endMatrixPair]
  have z₂ (v:SpaceModel) : endMatrixPair h v 0=0:=by simp [endMatrixPair]
  change chartB G x (eAxis 0) (eAxis 0)=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [zeroShift,tm,x0,z₁,mul_one,mul_one,add_zero]
  · intro v hv
    change v 0=0 at hv
    change chartB G x (eAxis 0) v=0 ∧ chartB G x v (eAxis 0)=0
    rw [zeroShift,zeroShift,x0,z₁,z₂,tm,hv];simp
  · intro v w hv hw
    change v 0=0 at hv
    change chartB G x v w=_
    rw [zeroShift,hv,mul_zero,zero_mul,zero_add];rfl
  · change chartB F x (eAxis 0) (eAxis 0)=0
    rw [b,sub_self]
  · intro v hv
    change v 0=0 at hv
    change chartB F x v (eAxis 0)=j v ∧ chartB F x (eAxis 0) v= -j v
    rw [b,b,tm,hv];simp
  · intro v w hv hw
    change v 0=0 at hv
    change w 0=0 at hw
    change chartB F x v w=0
    rw [b,hv,hw,mul_zero,mul_zero,sub_self]

#print axioms actual_recovery_three_actual_electric_gradient_axes_identify_the_entire_native_Maxwell_wedge
#print axioms actual_recovery_same_zero_shift_metric_and_normal_electric_field_give_the_forward_horizontal_slots
end
end EMClassification.Tod3.Recovery