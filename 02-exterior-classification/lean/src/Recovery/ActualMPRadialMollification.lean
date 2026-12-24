import integration_tod3.RecoveryActualMPAnnularIntegral
import integration_tod3.RecoveryActualMPRegularMeanValue

/-! Actual centered radial smoothing fixes the same potential at
a regular point with its proven spherical mean identity. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_radial_average_preserves_regular_potential
    (V : SpaceModel→ℝ) (a : SpaceModel) (k : ℝ→ℝ) (R : ℝ)
    (outside : ∀ r≥R,k r=0)
    (mean : ∀ r∈Ioo (0:ℝ) R,actualMPSphericalMean V a r=4*Real.pi*V a)
    (Vk : Integrable (fun x=>k ‖x-a‖*V x) volume)
    (ki : Integrable (fun x : SpaceModel=>k ‖x-a‖) volume) :
    (∫ x,k ‖x-a‖*V x)=(∫ x : SpaceModel,k ‖x-a‖)*V a := by
  rw [actual_MP_Haar_polar_radial_first _ Vk a,actual_MP_Haar_polar_radial_first _ ki a,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r h
  have rp : 0<r := h
  have rd (ang : GraphUnitSphere) : ‖actualMPGreenSpherePoint a r ang-a‖=r := by
    rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_pos rp]
  simp only [rd,integral_const_mul,integral_const,actualNewton_sphere_area,smul_eq_mul]
  change r^2*(k r*actualMPSphericalMean V a r)=r^2*(4*Real.pi*k r)*V a
  by_cases x : r<R
  · rw [mean r ⟨rp,x⟩]
    ring
  · simp only [outside r (le_of_not_gt x),mul_zero,zero_mul]

theorem actual_MP_radial_average_preserves_with_true_unit_mass
    (V : SpaceModel→ℝ) (a : SpaceModel) (k : ℝ→ℝ) (R : ℝ)
    (outside : ∀ r≥R,k r=0)
    (mean : ∀ r∈Ioo (0:ℝ) R,actualMPSphericalMean V a r=4*Real.pi*V a)
    (Vk : Integrable (fun x=>k ‖x-a‖*V x) volume)
    (ki : Integrable (fun x : SpaceModel=>k ‖x-a‖) volume)
    (mass : (∫ x : SpaceModel,k ‖x-a‖)=1) :
    (∫ x,k ‖x-a‖*V x)=V a := by
  rw [actual_MP_radial_average_preserves_regular_potential V a k R outside mean Vk ki,mass,one_mul]

theorem actual_MP_radial_test_integrable_in_actual_regular_ball
    (V : SpaceModel→ℝ) (a : SpaceModel) (k : ℝ→ℝ) (R : ℝ)
    (outside : ∀ r≥R,k r=0) (kc : Continuous k)
    (Vb : ContinuousOn V (closedBall a R)) :
    Integrable (fun x=>k ‖x-a‖*V x) volume := by
  let p := fun x=>k ‖x-a‖*V x
  have c : ContinuousOn p (closedBall a R) :=
    (kc.comp (continuous_id.sub continuous_const).norm).continuousOn.mul Vb
  have I : IntegrableOn p (closedBall a R) volume := c.integrableOn_compact (isCompact_closedBall a R)
  have q : (closedBall a R).indicator p=p := by
    funext x
    by_cases h : x∈closedBall a R
    · exact indicator_of_mem h p
    · have D : R≤‖x-a‖ := (not_le.mp (by simpa only [mem_closedBall,dist_eq_norm] using h)).le
      rw [indicator_of_notMem h]
      change 0=k ‖x-a‖*V x
      rw [outside _ D,zero_mul]
  change Integrable p volume
  rw [←q]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr I

#print axioms actual_MP_radial_average_preserves_regular_potential
#print axioms actual_MP_radial_average_preserves_with_true_unit_mass
#print axioms actual_MP_radial_test_integrable_in_actual_regular_ball
end
end EMClassification.Tod3.Recovery
