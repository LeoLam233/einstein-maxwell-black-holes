import integration_tod3.RecoveryActualMPAnnularIntegral

/-! Original positive harmonic potential on a genuine small
annulus. The exact spherical mean A+B/r gives a true O(r²)
physical L¹ shell bound; there is no angular L∞ assumption. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff Interval
noncomputable section

theorem actual_MP_annulus_integration_from_native_mean
    (V : SpaceModel→ℝ) (a : SpaceModel) (u v : ℝ) (u0 : 0<u) (uv : u≤v) (A B : ℝ)
    (hV : ContinuousOn V (actualMPClosedAnnulus a u v))
    (mean : ∀ r∈Icc u v,actualMPSphericalMean V a r=A+B/r) :
    (∫ x in actualMPClosedAnnulus a u v,V x)=A*(v^3-u^3)/3+B*(v^2-u^2)/2 := by
  rw [actual_MP_true_annulus_integral V a u v u0 hV]
  have E : (∫ r in Icc u v,r^2*actualMPSphericalMean V a r)=∫ r in Icc u v,A*r^2+B*r := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have r0 : 0<r := u0.trans_le hr.1
    change r^2*actualMPSphericalMean V a r=A*r^2+B*r
    rw [mean r hr]
    field_simp [r0.ne']
  rw [E,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le uv]
  let f := fun r : ℝ=>A*r^3/3+B*r^2/2
  have D (r : ℝ) : HasDerivAt f (A*r^2+B*r) r := by
    have c : HasDerivAt (fun q : ℝ=>q) 1 r := hasDerivAt_id r
    have q := ((((c.pow 3).const_mul A).div_const 3).add (((c.pow 2).const_mul B).div_const 2))
    convert q using 1
    simp only [show (3-1:ℕ)=2 by norm_num,show (2-1:ℕ)=1 by norm_num,pow_one,
      Nat.cast_ofNat,mul_one]
    ring
  have cont : Continuous (fun r : ℝ=>A*r^2+B*r) :=
    (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)
  have Q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=v)
    (fun t _=>D t) (cont.intervalIntegrable u v)
  rw [Q]
  unfold f
  ring

theorem actual_MP_inner_annular_L1_from_positive_mean
    (V : SpaceModel→ℝ) (a : SpaceModel) (r A B : ℝ)
    (r0 : 0 < r) (r1 : r≤1) (_B0 : 0≤B)
    (hV : ContinuousOn V (actualMPClosedAnnulus a (r/2) (2*r)))
    (V0 : ∀ x∈actualMPClosedAnnulus a (r/2) (2*r),0≤V x)
    (mean : ∀ t∈Icc (r/2) (2*r),actualMPSphericalMean V a t=A+B/t) :
    (∫ x in actualMPClosedAnnulus a (r/2) (2*r),|V x|)≤
      ((63/24:ℝ)*|A|+(15/8)*B)*r^2 := by
  have E := actual_MP_annulus_integration_from_native_mean V a (r/2) (2*r) (by positivity)
    (by linarith only [r0]) A B hV mean
  have t : (∫ x in actualMPClosedAnnulus a (r/2) (2*r),|V x|)=
      ∫ x in actualMPClosedAnnulus a (r/2) (2*r),V x :=
    setIntegral_congr_fun (actual_MP_closed_annulus_is_compact a (r/2) (2*r)).isClosed.measurableSet
      (fun x hx=>abs_of_nonneg (V0 x hx))
  rw [t,E]
  have Q : r^3≤r^2 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr r1)]
  have P : (63/24:ℝ)*A*r^3≤(63/24:ℝ)*|A| * r^2 := by
    calc
      _≤(63/24:ℝ)*|A| * r^3 := by
        have N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self A) (by norm_num : (0:ℝ)≤63/24))
          (pow_nonneg r0.le 3)
        exact N
      _≤_ := mul_le_mul_of_nonneg_left Q (by positivity)
  have E' : A*((2*r)^3-(r/2)^3)/3+B*((2*r)^2-(r/2)^2)/2=
      (63/24:ℝ)*A*r^3+(15/8)*B*r^2 := by ring
  rw [E']
  linarith only [P]

#print axioms actual_MP_annulus_integration_from_native_mean
#print axioms actual_MP_inner_annular_L1_from_positive_mean
end
end EMClassification.Tod3.Recovery
