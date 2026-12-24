import TOD2_NORM_HARMONIC_ACTUAL_SEPARATED_NEWTON_HESSIAN_R3
import TOD2_NORM_HARMONIC_ACTUAL_FAR_SOURCE_HESSIAN_PRICE_R2

/-! Same separated integrals for the actual Hessian (degree -3)
and its actual two-point difference envelope (degree -4).
In the middle region the original origin weights are not shifted. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_separated_inverse_power_middle
    (f K:SpaceModel→ℝ) (x:SpaceModel) (S:Set SpaceModel)
    (R ell p k A B:ℝ) (R0:0<R) (ell0:0<ell) (p3:p<3) (k0:0≤k)
    (A0:0≤A) (B0:0≤B) (SM:MeasurableSet S) (FM:Measurable f) (KM:Measurable K)
    (data:∀y,y≠0→|f y|≤A*‖y‖^(-p))
    (geo:∀y∈S,‖y‖<R ∧ ell≤‖x-y‖)
    (bound:∀y∈S,|K y|≤B*‖x-y‖^(-k)) :
    Integrable (S.indicator (fun y=>K y*f y)) volume ∧
      (∫ y,|(S.indicator (fun z=>K z*f z)) y|)≤
        (A*B*ell^(-k))*((4*Real.pi)*R^(3-p)/(3-p)) := by
  let W := S.indicator (fun y=>K y*f y)
  let Q := actualRestNewtonNear 0 R (-p)
  let C := A*B*ell^(-k)
  have C0 : 0≤C := by unfold C;positivity
  have qi := actual_rest_Newton_shifted_near_power 0 R (-p) R0 (by linarith only [p3])
  have Q0 (y:SpaceModel) : 0≤Q y := by
    unfold Q actualRestNewtonNear graphNewtonNearHolder
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have M : Measurable W := (KM.mul FM).indicator SM
  have L (y:SpaceModel) (Y:y≠0) : |W y|≤C*Q y := by
    by_cases h:y∈S
    · have D := Real.rpow_le_rpow_of_nonpos ell0 (geo y h).2 (neg_nonpos.mpr k0)
      have V : Q y=‖y‖^(-p) := by
        simpa only [Q,sub_zero] using actual_rest_Newton_near_power_at_nonzero_point
          (0:SpaceModel) y R (-p) Y (by simpa only [sub_zero] using (geo y h).1)
      rw [show W y=K y*f y from indicator_of_mem h _,abs_mul,V]
      exact (mul_le_mul ((bound y h).trans (mul_le_mul_of_nonneg_left D B0)) (data y Y)
        (abs_nonneg _) (by positivity)).trans_eq (by unfold C;ring)
    · rw [show W y=0 from indicator_of_notMem h _,abs_zero]
      exact mul_nonneg C0 (Q0 y)
  have N : ∀ᵐ y ∂(volume:Measure SpaceModel),y≠(0:SpaceModel) := by rw [ae_iff];simp
  have Qc : Integrable (fun y=>C*Q y) volume := qi.1.const_mul C
  have Ael := N.mono L
  have Wi : Integrable W volume := Qc.mono' M.aestronglyMeasurable
    (Ael.mono (fun y H=>by simpa only [Real.norm_eq_abs] using H))
  refine ⟨Wi,?_⟩
  have E := integral_mono_ae Wi.abs Qc Ael
  rw [integral_const_mul,qi.2] at E
  simpa only [C,div_eq_mul_inv,show -p+3=3-p by ring,mul_assoc] using E

theorem norm_actual_harmonic_separated_inverse_power_far
    (f K:SpaceModel→ℝ) (x:SpaceModel) (S:Set SpaceModel)
    (R p k A B:ℝ) (R0:0<R) (R2:2*‖x‖≤R) (pk:3<p+k) (k0:0≤k)
    (A0:0≤A) (B0:0≤B) (SM:MeasurableSet S) (FM:Measurable f) (KM:Measurable K)
    (data:∀y,y≠0→|f y|≤A*‖y‖^(-p))
    (geo:∀y∈S,R<‖y‖)
    (bound:∀y∈S,|K y|≤B*‖x-y‖^(-k)) :
    Integrable (S.indicator (fun y=>K y*f y)) volume ∧
      (∫ y,|(S.indicator (fun z=>K z*f z)) y|)≤
        (A*B*(2:ℝ)^k)*((4*Real.pi)*R^(3-p-k)/(p+k-3)) := by
  let W := S.indicator (fun y=>K y*f y)
  let Q := fun y:SpaceModel=>actualRestRadialTail R (-p-k) ‖y‖
  let C := A*B*(2:ℝ)^k
  have C0 : 0≤C := by unfold C;positivity
  have qi := actual_rest_true_radial_power_tail_integrable R (-p-k) R0 (by linarith only [pk])
  have Q0 (y:SpaceModel) : 0≤Q y := by
    unfold Q actualRestRadialTail
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have WM : Measurable W := (KM.mul FM).indicator SM
  have Ael (y:SpaceModel) : |W y|≤C*Q y := by
    by_cases U:y∈S
    · have Y := R0.trans (geo y U)
      have t : ‖y‖/2≤‖x-y‖ := by
        have J : ‖y‖≤‖x-y‖+‖x‖ := by
          have V := norm_sub_le x (x-y)
          rw [show x-(x-y)=y by abel,add_comm] at V
          exact V
        linarith only [J,R2,geo y U]
      have P := Real.rpow_le_rpow_of_nonpos (div_pos Y (by norm_num)) t (neg_nonpos.mpr k0)
      have hQ : Q y=‖y‖^(-p-k) :=
        indicator_of_mem (show ‖y‖∈Ioi R from geo y U) _
      rw [show W y=K y*f y from indicator_of_mem U _,abs_mul,hQ]
      refine (mul_le_mul ((bound y U).trans (mul_le_mul_of_nonneg_left P B0))
        (data y (norm_pos_iff.mp Y)) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.div_rpow Y.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,
        show -p-k= -k+(-p) by ring,Real.rpow_add Y]
      unfold C
      ring
    · rw [show W y=0 from indicator_of_notMem U _,abs_zero]
      exact mul_nonneg C0 (Q0 y)
  have Qi : Integrable (fun y=>C*Q y) volume := qi.1.const_mul C
  have Wi : Integrable W volume := Qi.mono' WM.aestronglyMeasurable
    (Eventually.of_forall (fun y=>by simpa only [Real.norm_eq_abs] using Ael y))
  refine ⟨Wi,?_⟩
  have Y := integral_mono Wi.abs Qi Ael
  rw [integral_const_mul,qi.2] at Y
  simpa only [C,show -p-k+3=3-p-k by ring,show -(3-p-k)=p+k-3 by ring] using Y

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_separated_inverse_power_middle
#print axioms EMClassification.norm_actual_harmonic_separated_inverse_power_far
