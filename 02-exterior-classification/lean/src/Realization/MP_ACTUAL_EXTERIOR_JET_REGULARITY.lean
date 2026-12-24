import TOD2_REALIZATION_MP_ACTUAL_LOG_HARMONIC_JETS_R4
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The literal finite MP potential and its gradient are
locally smooth at every original punctured exterior point.
This licenses identification of its already verified line jets
with actual chartPartial, not merely coordinate secants. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 3500000

private theorem norm_MP_ContDiffAt_finite_sum
    {I:Type*} (x:Spatial) (f:I→Spatial→ℝ) (s:Finset I)
    (H:∀i∈s,ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun z=>∑i∈s,f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffAt_const (c:=(0:ℝ)))
  | @insert i s Hs IH =>
    simp only [Finset.sum_insert Hs]
    exact (H i (Finset.mem_insert_self _ _)).add
      (IH (fun j hj=>H j (Finset.mem_insert_of_mem hj)))

theorem norm_MP_actual_ambient_radius_smooth_away (c x:Spatial) (away:x≠c) :
    ContDiffAt ℝ ∞ (mpActualAmbientRadius c) x ∧ 0<mpActualAmbientRadius c x := by
  have rx : 0<spatialDot (x-c) (x-c) := norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away)
  have P (i:Fin 3) : ContDiffAt ℝ ∞ (fun y:Spatial=>y i-c i) x :=
    ((ContinuousLinearMap.proj i : Spatial→L[ℝ]ℝ).contDiff.contDiffAt).sub contDiffAt_const
  have R : ContDiffAt ℝ ∞ (fun y:Spatial=>spatialDot (y-c) (y-c)) x := by
    unfold spatialDot
    exact norm_MP_ContDiffAt_finite_sum x (fun i y=>(y i-c i)*(y i-c i)) Finset.univ
      (fun i _=>(P i).mul (P i))
  exact ⟨R.sqrt rx.ne',Real.sqrt_pos.mpr rx⟩

namespace MPCenters
variable {k:ℕ}

theorem actualMP_native_exterior_smooth_field_and_axis_gradient
    (P:MPCenters k) (x:P.Exterior) :
    ContDiffAt ℝ ∞ P.actualMPAmbientH x.val ∧
      ∀i:Fin 3,ContDiffAt ℝ ∞ (fun y=>P.actualMPAmbientAxisGradient y i) x.val := by
  have H (i:Fin k) := norm_MP_actual_ambient_radius_smooth_away (P.center i) x.val (x.property i)
  refine ⟨?_,?_⟩
  · unfold actualMPAmbientH
    apply contDiffAt_const.add
    exact norm_MP_ContDiffAt_finite_sum x.val _ Finset.univ
      (fun i _=>contDiffAt_const.div (H i).1 (H i).2.ne')
  · intro i
    unfold actualMPAmbientAxisGradient mpActualCoulombGradient
    refine norm_MP_ContDiffAt_finite_sum x.val _ Finset.univ (fun j _=>?_ )
    have U : ContDiffAt ℝ ∞ (fun y:Spatial=>y i-P.center j i) x.val :=
      ((ContinuousLinearMap.proj i : Spatial→L[ℝ]ℝ).contDiff.contDiffAt).sub contDiffAt_const
    exact ((contDiffAt_const.mul U).div ((H j).1.pow 3) (pow_ne_zero _ (H j).2.ne')).neg

theorem actualMP_native_exterior_log_first_grad_smooth (P:MPCenters k) (x:P.Exterior) :
    ContDiffAt ℝ ∞ (fun y=>Real.log (P.actualMPAmbientH y)) x.val ∧
      ∀i:Fin 3,ContDiffAt ℝ ∞ (fun y=>P.actualMPAmbientLogGradient y i) x.val := by
  obtain ⟨h,g⟩ := P.actualMP_native_exterior_smooth_field_and_axis_gradient x
  exact ⟨h.log (P.actualMPAmbientH_pos x.val).ne',
    fun i=>(g i).div h (P.actualMPAmbientH_pos x.val).ne'⟩

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_actual_ambient_radius_smooth_away
#print axioms EMClassification.MPCenters.actualMP_native_exterior_smooth_field_and_axis_gradient
#print axioms EMClassification.MPCenters.actualMP_native_exterior_log_first_grad_smooth
