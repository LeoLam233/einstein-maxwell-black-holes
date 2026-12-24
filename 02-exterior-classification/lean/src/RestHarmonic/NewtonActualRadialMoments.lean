import integration_tod3.RecoveryActualMPAnnularIntegral
import integration_tod3.SpinActualExhaustionBudget
import TOD4_SCHAUDER_RADIAL_INTEGRALS_R2

/-! The genuine Euclidean Haar annular moments behind the ordinary
rest-frame Newton bootstrap of C30R §5. The tail price works at any
real decaying exponent, not only the critical r⁻⁴ endpoint. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4 Recovery SpinRigidity
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def actualRestRadialAnnulus (a b : ℝ) : Set SpaceModel :=
  actualMPClosedAnnulus 0 a b

theorem actual_rest_radial_annulus_mem (x : SpaceModel) (a b : ℝ) :
    x∈actualRestRadialAnnulus a b ↔ ‖x‖∈Icc a b := by
  simp only [actualRestRadialAnnulus,actualMPClosedAnnulus,Set.mem_ofPred_eq,sub_zero]

theorem actual_rest_radial_power_continuous_on_annulus (a b q : ℝ) (a0 : 0<a) :
    ContinuousOn (fun x : SpaceModel=>‖x‖^q) (actualRestRadialAnnulus a b) := by
  intro x hx
  have h : 0<‖x‖ := a0.trans_le ((actual_rest_radial_annulus_mem x a b).mp hx).1
  exact (continuous_norm.continuousAt.rpow_const (Or.inl h.ne')).continuousWithinAt

theorem actual_rest_radial_power_in_true_annular_measure (a b q : ℝ) (a0 : 0<a) :
    (∫ x in actualRestRadialAnnulus a b,‖x‖^q)=
      (4*Real.pi)*(∫ r in Icc a b,r^(2+q)) := by
  unfold actualRestRadialAnnulus
  rw [actual_MP_true_annulus_integral (fun x : SpaceModel=>‖x‖^q) 0 a b a0
    (actual_rest_radial_power_continuous_on_annulus a b q a0)]
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have h : 0<r := a0.trans_le hr.1
  have S : actualMPSphericalMean (fun x : SpaceModel=>‖x‖^q) 0 r=(4*Real.pi)*r^q := by
    unfold actualMPSphericalMean
    have E (v : GraphUnitSphere) : ‖actualMPGreenSpherePoint 0 r v‖=r := by
      rw [←dist_zero_right,actual_MP_sphere_ray_dist,abs_of_pos h]
    simp only [E,integral_const,actualNewton_sphere_area,smul_eq_mul]
  change r^2*actualMPSphericalMean (fun x : SpaceModel=>‖x‖^q) 0 r=(4*Real.pi)*r^(2+q)
  rw [S,Real.rpow_add h]
  have z : r^(2:ℝ)=r^2 := Real.rpow_natCast r 2
  rw [z]
  ring

theorem actual_rest_radial_power_interval_primitive (a b p : ℝ) (a0 : 0<a) (ab : a≤b)
    (p0 : p+1≠0) :
    (∫ r in Icc a b,r^p)=b^(p+1)/(p+1)-a^(p+1)/(p+1) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ab]
  have H (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt (fun y : ℝ=>y^(p+1)/(p+1)) (x^p) x := by
    rw [uIcc_of_le ab] at hx
    have h : 0<x := a0.trans_le hx.1
    have D := (Real.hasDerivAt_rpow_const (p:=p+1) (Or.inl h.ne')).div_const (p+1)
    rw [show p+1-1=p by ring,show (p+1)*x^p/(p+1)=x^p by field_simp [p0]] at D
    exact D
  have I : IntervalIntegrable (fun x : ℝ=>x^p) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le ab] at hx
    exact (continuousAt_id.rpow_const (Or.inl (a0.trans_le hx.1).ne')).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt H I

def actualRestRadialTail (R q r : ℝ) : ℝ :=
  (Ioi R).indicator (fun t=>t^q) r

theorem actual_rest_radial_tail_weight (R q : ℝ) (R0 : 0<R) :
    (fun r : ℝ=>r^2 • actualRestRadialTail R q r)=
      (Ioi R).indicator (fun r=>r^(2+q)) := by
  funext r
  by_cases hr : r∈Ioi R
  · have p : 0<r := R0.trans hr
    rw [actualRestRadialTail,indicator_of_mem hr,indicator_of_mem hr,smul_eq_mul,
      ←Real.rpow_natCast,←Real.rpow_add p]
    norm_num
  · simp only [actualRestRadialTail,indicator_of_notMem hr,smul_zero]

theorem actual_rest_true_radial_power_tail_integrable (R q : ℝ) (R0 : 0<R) (q0 : q< -3) :
    let f := fun x : SpaceModel=>actualRestRadialTail R q ‖x‖
    Integrable f volume ∧ (∫ x,f x)=(4*Real.pi)*R^(q+3)/(-(q+3)) := by
  let C := Ioi R
  have sub : C⊆Ioi 0 := Ioi_subset_Ioi R0.le
  have dim : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  have p : 2+q< -1 := by linarith only [q0]
  have I : IntegrableOn (fun r : ℝ=>r^(2+q)) C volume := (integrableOn_Ioi_rpow_iff R0).mpr p
  have I' : IntegrableOn (C.indicator (fun r=>r^(2+q))) (Ioi (0:ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr I).integrableOn
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure SpaceModel),dim]
    exact (actual_rest_radial_tail_weight R q R0).symm ▸ I'
  · rw [integral_fun_norm_addHaar (volume : Measure SpaceModel),dim]
    change ((3:ℕ) • (volume : Measure SpaceModel).real (ball 0 1) •
      (∫ r : ℝ in Ioi 0,r^2 • actualRestRadialTail R q r))=_
    rw [actual_rest_radial_tail_weight R q R0,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr sub,
      integral_Ioi_rpow_of_lt p R0,show 2+q+1=q+3 by ring]
    simp only [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,one_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3),nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    rw [div_neg]
    ring

#print axioms actual_rest_radial_power_in_true_annular_measure
#print axioms actual_rest_radial_power_interval_primitive
#print axioms actual_rest_true_radial_power_tail_integrable
end
end EMClassification.Tod3.RestNewton