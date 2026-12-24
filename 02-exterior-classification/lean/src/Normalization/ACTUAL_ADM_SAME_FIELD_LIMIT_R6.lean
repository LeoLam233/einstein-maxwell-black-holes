import TOD2_NORM_ACTUAL_ADM_FROM_SAME_STATIONARY_CUT_R4
import integration_tod3.RestActualQuantitativePhysicalLog

/-! C30R original rest mass on the one physical stationary chart.
This consumes the same filled exterior jets, but integrates the
actual unfilled spatial metric on the physical far spheres. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestHarmonic Tod3.RestNewton
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_ADM_same_physical_uniform_sphere_rate
    {V:Set SpaceTimeModel} {C:RestActualStationaryChart V} {τ S:ℝ}
    (L:RestActualCriticalPhysicalData C τ S)
    (tail:∀ x:SpaceModel,S < ‖x‖ → restTimeWrittenSlice τ x∈V) :
    let B := L.coefficient (Sum.inl (0,0))
    ∃K≥0,∀r:ℝ,max (2*L.radius) 2<r→
      |normOriginalADMSphereMass (normActualMetricOnRestCut C τ) r-B/2|
        ≤(9/2)*K*((1+Real.log r)/r) := by
  let B := L.coefficient (Sum.inl (0,0))
  let h := normActualMetricOnRestCut C τ
  obtain ⟨K,K0,price⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  have iso := (rest_actual_harmonic_critical_coefficient_is_isotropic L tail).2
  refine ⟨K,K0,?_⟩
  intro r rL
  have r0 : 0<r := (by norm_num : (0:ℝ)<2).trans ((le_max_right _ _).trans_lt rL)
  have rR : 2*L.radius<r := (le_max_left _ _).trans_lt rL
  have Sr : S<r := L.radius_gt_original.trans (by linarith only [rR,L.radius_pos])
  have U (n:NormADMUnitSphere) (k i j:Ix3) :
      |normOriginalADMJet h r n k i j-normADMIsotropicMonopoleJet B n k i j|≤
        K*((1+Real.log r)/r) := by
    let x : SpaceModel := r • n.val
    have len : ‖x‖=r := by
      have nn : ‖n.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using n.property
      simp only [x,norm_smul,Real.norm_eq_abs,abs_of_pos r0,nn,mul_one]
    let a := L.coefficient (Sum.inl (i.succ,j.succ))
    have T := norm_actual_rest_cut_PrimaryDerivative C τ x (tail _ (by rwa [len])) k i j
    have P := (price x (by rwa [len]) (Sum.inl (i.succ,j.succ))).2 k
    change |graphDir (endUnitAxis k) (C.state τ (Sum.inl (i.succ,j.succ))) x+
      a*‖x‖^(-3:ℝ)*x k|≤K*((1+Real.log ‖x‖)/‖x‖^3) at P
    rw [len,←T] at P
    have A : a=B*(if i=j then 1 else 0) := by
      show L.coefficient (Sum.inl (i.succ,j.succ))=_
      have I := iso i j
      change L.coefficient (Sum.inl (i.succ,j.succ))=(if i=j then B else 0) at I
      rw [I]
      by_cases hij:i=j <;> simp [hij]
    have R : r^(-3:ℝ)=(r^3)⁻¹ := by
      rw [show (-3:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg r0.le]
      exact congrArg (fun z:ℝ=>z⁻¹) (Real.rpow_natCast r 3)
    rw [R,show x k=r*n.val k from rfl] at P
    have D := mul_le_mul_of_nonneg_left P (sq_nonneg r)
    rw [←abs_of_nonneg (sq_nonneg r),←abs_mul] at D
    have E :
        r^2*(fderiv ℝ (fun y=>h y i j) x (endUnitAxis k)+a*(r^3)⁻¹*(r*n.val k))=
          normOriginalADMJet h r n k i j-normADMIsotropicMonopoleJet B n k i j := by
      unfold normOriginalADMJet normADMIsotropicMonopoleJet
      rw [A]
      field_simp [r0.ne']
      ring
    have D' : |r^2*(fderiv ℝ (fun y=>h y i j) x (endUnitAxis k)+
      a*(r^3)⁻¹*(r*n.val k))|≤r^2*(K*((1+Real.log r)/r^3)) := by
      simpa only [abs_of_nonneg (sq_nonneg r)] using D
    rw [E] at D'
    exact D'.trans_eq (by field_simp [r0.ne'])
  have I := norm_actual_original_ADM_sphere_integrable L tail r rR
  exact (norm_actual_ADM_uniform_jet_error_to_sphere_mass h r B _ U I).trans_eq (by ring)

theorem norm_actual_ADM_same_physical_sphere_mass_limit
    {V:Set SpaceTimeModel} {C:RestActualStationaryChart V} {τ S:ℝ}
    (L:RestActualCriticalPhysicalData C τ S)
    (tail:∀ x:SpaceModel,S < ‖x‖ → restTimeWrittenSlice τ x∈V) :
    Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop
      (𝓝 (L.coefficient (Sum.inl (0,0))/2)) := by
  obtain ⟨K,_,W⟩ := norm_actual_ADM_same_physical_uniform_sphere_rate L tail
  let c := (9/2:ℝ)*K
  have H : Tendsto (fun r:ℝ=>c*((1+Real.log r)/r)) atTop (𝓝 0) := by
    apply (actual_rest_affine_log_over_radius_zero (c*(1+Real.log 2)) c).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [Real.log_div hr.ne' (by norm_num : (2:ℝ)≠0)]
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) ?_ H
  filter_upwards [eventually_gt_atTop (max (2*L.radius) 2)] with r hr
  simpa only [Real.norm_eq_abs,mul_assoc,c] using W r hr

end
end EMClassification
#print axioms EMClassification.norm_actual_ADM_same_physical_uniform_sphere_rate
#print axioms EMClassification.norm_actual_ADM_same_physical_sphere_mass_limit
