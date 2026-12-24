import TOD2_REALIZATION_MP_ACTUAL_SIGNED_RADIAL_DET_AND_DUAL
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2

/-! C30R §9. The actual MP signed fields give both strict clock
signs and the exact raised normal at a root. Neither the surface
gravity nor a positive temporal clock is assumed. -/
namespace EMClassification.MPCenters
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {k:ℕ}

def mpActualSignedNativeMetric (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial)
    (u v:KNConverse.KNModelVelocity) : ℝ :=
  P.mpSignedActualRadialTime i ε x u.1 v.1+P.mpSignedCollarMetricAngular i x*spatialDot u.2 v.2

theorem mp_actual_original_signed_root_raises_dr_to_the_same_Killing_generator
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (ε2:ε^2=1) (n:Spatial)
    (u:KNConverse.KNModelVelocity) :
    P.mpActualSignedNativeMetric i ε (0,n) ((ε,0),0) u=u.1.2 := by
  have ⟨T,C,D,A⟩:=P.mpSignedCollar_real_horizon_coefficients i ε n (P.mass_pos i).ne'
  unfold mpActualSignedNativeMetric mpSignedActualRadialTime spatialDot
  simp [T,C,D,A]
  rw [←mul_assoc,←pow_two,ε2,one_mul]

theorem mp_actual_original_signed_root_Killing_square_has_zero_total_jet
    (P:MPCenters k) (i:Fin k) (n:Spatial) :
    P.mpSignedCollarMetricTime i (0,n)=0 ∧
      fderiv ℝ (P.mpSignedCollarMetricTime i) (0,n)=0 := by
  let f:=fun x:ℝ×Spatial=>x.1/P.mpSignedCollarDenominator i x
  have F : ContDiffAt ℝ ∞ f (0,n) := by
    have S := P.actualMPRegularSignedFactor_at_horizon_smooth i n
    have D : ContDiffAt ℝ ∞ (P.mpSignedCollarDenominator i) (0,n) := by
      unfold mpSignedCollarDenominator mpCollarRegular
      exact (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).add ((contDiffAt_fst.pow 2).mul S)
    have P0 : P.mpSignedCollarDenominator i (0,n)≠0 := by
      simpa [mpSignedCollarDenominator,mpCollarRegular] using (P.mass_pos i).ne'
    exact contDiffAt_fst.div D P0
  have H : f (0,n)=0:=by simp [f]
  have R := (((F.differentiableAt (by simp)).hasFDerivAt).pow 2).neg
  refine ⟨by simp [mpSignedCollarMetricTime],?_⟩
  exact R.fderiv.trans (by simp [H])

theorem mp_actual_original_signed_root_observer_and_clock_norms_exact
    (P:MPCenters k) (i:Fin k) (ε C:ℝ) (ε2:ε^2=1) (n:Spatial) :
    let β:=P.actualMPRegularSignedFactor i 0 n
    let V:KNConverse.KNModelVelocity:=((C,-ε),0)
    let α:=((1,-ε*C):ℝ×ℝ)
    let dv:=(-P.mpSignedCollarMetricRadial i (0,n)*α.1+
        P.mpSignedCollarMetricCross i ε (0,n)*α.2,
      P.mpSignedCollarMetricCross i ε (0,n)*α.1-P.mpSignedCollarMetricTime i (0,n)*α.2)
    P.mpActualSignedNativeMetric i ε (0,n) V V= -2*C+4*P.mass i*β ∧
    α.1*dv.1+α.2*dv.2= -2*C-4*P.mass i*β ∧
    P.mpActualSignedNativeMetric i ε (0,n) V ((1,0),0)= -1 := by
  intro β V α dv
  have ⟨T,Cε,D,A⟩:=P.mpSignedCollar_real_horizon_coefficients i ε n (P.mass_pos i).ne'
  change P.mpSignedCollarMetricRadial i (0,n)=4*P.mass i*β at D
  constructor
  · unfold mpActualSignedNativeMetric mpSignedActualRadialTime V spatialDot
    simp only [T,Cε,D,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,zero_mul,zero_add]
    linear_combination (-2*C+4*P.mass i*β)*ε2
  constructor
  · simp only [dv,α,T,Cε,D,zero_mul,sub_zero,one_mul]
    linear_combination -2*C*ε2
  · unfold mpActualSignedNativeMetric mpSignedActualRadialTime V spatialDot
    simp only [T,Cε,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,zero_mul,zero_add,mul_one]
    nlinarith only [ε2]

theorem mp_actual_original_signed_root_both_clock_signs_are_strict
    (P:MPCenters k) (i:Fin k) (C:ℝ) (n:Spatial)
    (B:2*P.mass i*|P.actualMPRegularSignedFactor i 0 n|+1<C) :
    let β:=P.actualMPRegularSignedFactor i 0 n
    (-2*C+4*P.mass i*β<0) ∧ (-2*C-4*P.mass i*β<0) := by
  intro β
  have U : β≤|β|:=le_abs_self _
  have L : -β≤|β|:=neg_le_abs _
  have positive:0≤4*P.mass i := mul_nonneg (by norm_num) (P.mass_pos i).le
  exact ⟨by linarith only [B,mul_le_mul_of_nonneg_left U positive],
    by linarith only [B,mul_le_mul_of_nonneg_left L positive]⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_signed_root_raises_dr_to_the_same_Killing_generator
#print axioms EMClassification.MPCenters.mp_actual_original_signed_root_Killing_square_has_zero_total_jet
#print axioms EMClassification.MPCenters.mp_actual_original_signed_root_observer_and_clock_norms_exact
#print axioms EMClassification.MPCenters.mp_actual_original_signed_root_both_clock_signs_are_strict
