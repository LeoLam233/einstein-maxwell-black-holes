import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_HESSIAN_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_POLAR_POLE_R7
import TOD4_SCHAUDER_NEWTON_ACTUAL_ANNULUS_R6

/-! An exact, non-asymptotic Newton regularization mass on a
genuine Euclidean centered ball. It is the whole trace, normalized
with 4π. No Dirac label is built into the definition. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphNewtonRegularBallMass (t r : ℝ) : ℝ := r^3*(r^2+t)^(-(3/2):ℝ)

theorem actualNewton_regular_mass_radial_derivative (t : ℝ) (ht : 0<t) (r : ℝ) :
    HasDerivAt (graphNewtonRegularBallMass t) (3*t*r^2*(r^2+t)^(-(5/2):ℝ)) r := by
  let Q := r^2+t
  have hq : 0<Q := add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  have hqD : HasDerivAt (fun s : ℝ=>s^2+t) (2*r) r := by
    have H := ((hasDerivAt_id' r).pow 2).add_const t
    exact H.congr_deriv (by simp [pow_one,mul_comm])
  have P := (Real.hasDerivAt_rpow_const (p:=(-(3/2):ℝ)) (x:=Q) (Or.inl hq.ne')).comp r hqD
  have D : HasDerivAt (fun z : ℝ=>z^3) (3*r^2) r := by
    simpa using hasDerivAt_pow 3 r
  have P' : HasDerivAt (fun s : ℝ=>(s^2+t)^(-(3/2):ℝ))
      ((-(3/2):ℝ)*Q^(-(3/2)-1:ℝ)*(2*r)) r := P
  have F := D.mul P'
  have E : Q^(-(3/2):ℝ)=Q*Q^(-(5/2):ℝ) := by
    calc
      _ = Q^((1:ℝ)+(-(5/2):ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hq,Real.rpow_one]
  apply F.congr_deriv
  change 3*(r^2)*Q^(-(3/2):ℝ)+r^3*((-(3/2):ℝ)*Q^(-(3/2)-1:ℝ)*(2*r)) =
    3*t*r^2*Q^(-(5/2):ℝ)
  rw [E,show (-(3/2):ℝ)-1= -(5/2) by norm_num]
  unfold Q
  ring

theorem actualNewton_regular_radial_mass_interval (t R : ℝ) (ht : 0<t) (hR : 0<R) :
    (∫ r : ℝ in Ioc (0:ℝ) R,3*t*r^2*(r^2+t)^(-(5/2):ℝ))=graphNewtonRegularBallMass t R := by
  have c : Continuous (fun r : ℝ=>(r^2+t)^(-(5/2):ℝ)) :=
    ((continuous_id.pow 2).add continuous_const).rpow_const (fun r=>Or.inl
      (show r^2+t≠0 from (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne'))
  have c' : Continuous (fun r : ℝ=>3*t*r^2*(r^2+t)^(-(5/2):ℝ)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul c
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _=>actualNewton_regular_mass_radial_derivative t ht r)
    (c'.intervalIntegrable (0:ℝ) R)
  rw [intervalIntegral.integral_of_le hR.le] at H
  simpa only [show graphNewtonRegularBallMass t 0=0 by simp [graphNewtonRegularBallMass],sub_zero] using H

theorem actualNewton_regular_mass_closed_ball (t R : ℝ) (ht : 0<t) (hR : 0<R) :
    (∫ x in graphNewtonAnnulus 0 R,∑ i : Ix3,graphNewtonRegularHessian t x i i)=
      graphNewtonRegularBallMass t R := by
  let A := graphNewtonAnnulus 0 R
  let K := fun x : SpaceModel =>3*graphNewtonScale*t*(graphNewtonQ x+t)^(-(5/2):ℝ)
  let F := A.indicator K
  have hA : IsCompact A := graphNewtonAnnulus_compact 0 R
  have hQ : Continuous graphNewtonQ := by
    rw [show graphNewtonQ=(fun y : SpaceModel=>‖y‖^2) from funext graphNewtonQ_norm]
    exact continuous_norm.pow 2
  have hK : Continuous K := continuous_const.mul ((hQ.add continuous_const).rpow_const (fun x=>Or.inl
    (show graphNewtonQ x+t≠0 from (add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) ht).ne')))
  have hI : Integrable F volume := (integrable_indicator_iff hA.measurableSet).mpr
    (hK.continuousOn.integrableOn_compact hA)
  have hRead (v : GraphUnitSphere) :
      (∫ r in Ioi (0:ℝ),r^2*F (r • v.val))=graphNewtonScale*graphNewtonRegularBallMass t R := by
    have hV : ‖v.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using v.property
    have hEq (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
        r^2*F (r • v.val)=(Ioc (0:ℝ) R).indicator
          (fun s=>graphNewtonScale*(3*t*s^2*(s^2+t)^(-(5/2):ℝ))) r := by
      have hN : ‖r • v.val‖=r := by rw [norm_smul,hV,mul_one,Real.norm_eq_abs,abs_of_pos hr]
      have hM : r • v.val∈A ↔ r∈Ioc (0:ℝ) R := by
        change (0≤‖r • v.val‖ ∧ ‖r • v.val‖≤R)↔(0<r ∧ r≤R)
        rw [hN]
        have hr₀ : 0<r := hr
        exact ⟨fun h=>⟨hr₀,h.2⟩,fun h=>⟨hr₀.le,h.2⟩⟩
      change r^2*A.indicator K (r • v.val)=_
      by_cases m : r∈Ioc (0:ℝ) R
      · rw [indicator_of_mem (hM.mpr m),indicator_of_mem m]
        change r^2*(3*graphNewtonScale*t*(graphNewtonQ (r • v.val)+t)^(-(5/2):ℝ))=_
        rw [graphNewtonQ_norm,hN]
        ring
      · rw [indicator_of_notMem (hM.not.mpr m),indicator_of_notMem m,mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self,integral_const_mul,actualNewton_regular_radial_mass_interval t R ht hR]
  simp_rw [actualNewtonRegular_trace t ht]
  change (∫ x in A,K x)=_
  rw [←integral_indicator hA.measurableSet,actualGraphPolar_integral_three F hI]
  simp_rw [hRead]
  rw [integral_const,actualNewton_sphere_area,smul_eq_mul]
  unfold graphNewtonScale
  field_simp [Real.pi_ne_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_mass_radial_derivative
#print axioms EMClassification.Tod4.actualNewton_regular_radial_mass_interval
#print axioms EMClassification.Tod4.actualNewton_regular_mass_closed_ball