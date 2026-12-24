import integration_tod3.RestActualLapseRadialBarrierJets
import integration_tod3.RestActualLapseEllipticAtMaximum

/-! Exact operator and first inward derivative of the genuine
C30R lapse barrier on a coordinate annulus. The sign is obtained
from the locally positive principal matrix and bounded real drift. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_lapse_barrier_radius_is_actual_distance_sq (y x : SpaceModel) :
    restMassLapseBarrierRadiusSquared y x=‖x-y‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem rest_mass_lapse_actual_radial_written_barrier_operator
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (y x : SpaceModel) (a R : ℝ) :
    restMassLapseWrittenOperator A b (restMassLapseAnnularBarrier y a R) x=
      2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x)*
        (2*a*spinPhysicalQuadratic (A x) (fun i=>x i-y i)-
          (∑ i : Ix3,A x i i)-(∑ i : Ix3,b x i*(x i-y i))) := by
  unfold restMassLapseWrittenOperator spinPhysicalQuadratic
  simp_rw [rest_mass_actual_annular_barrier_true_first,rest_mass_actual_annular_barrier_true_second]
  simp [Fin.sum_univ_three]
  ring

theorem rest_mass_lapse_actual_radial_barrier_annulus_operator_positive
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (y x : SpaceModel) (a R κ C : ℝ)
    (a0 : 0<a) (R0 : 0<R) (κ0 : 0<κ)
    (rx : R/2≤‖x-y‖)
    (price : C<2*a*κ*(R/2)^2)
    (lower : κ*‖x-y‖^2≤spinPhysicalQuadratic (A x) (fun i=>x i-y i))
    (upper : (∑ i : Ix3,A x i i)+(∑ i : Ix3,b x i*(x i-y i))≤C) :
    0<restMassLapseWrittenOperator A b (restMassLapseAnnularBarrier y a R) x := by
  rw [rest_mass_lapse_actual_radial_written_barrier_operator]
  apply mul_pos (mul_pos (by positivity) (Real.exp_pos _))
  have K : (R/2)^2≤‖x-y‖^2 :=
    pow_le_pow_left₀ (by positivity : 0≤R/2) rx 2
  have P : 2*a*κ*(R/2)^2≤2*a*spinPhysicalQuadratic (A x) (fun i=>x i-y i) := by
    calc
      _≤2*a*κ*‖x-y‖^2 := mul_le_mul_of_nonneg_left K (by positivity)
      _=_:= by ring
      _≤_ := mul_le_mul_of_nonneg_left lower (by positivity)
  linarith only [price,P,upper]

theorem rest_mass_lapse_actual_radial_barrier_inward_direction
    (y x : SpaceModel) (a R : ℝ) :
    fderiv ℝ (restMassLapseAnnularBarrier y a R) x (y-x)=
      2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x)*‖x-y‖^2 := by
  calc
    _=∑ i : Ix3,(y-x) i*normCutSpatialPartial (restMassLapseAnnularBarrier y a R) x i := by
      conv_lhs => rw [←sum_smul_endUnitAxis (y-x)]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    _=_ := by
      simp_rw [rest_mass_actual_annular_barrier_true_first]
      rw [←rest_mass_lapse_barrier_radius_is_actual_distance_sq]
      have E : (2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x))*
          restMassLapseBarrierRadiusSquared y x=
          ∑ i : Ix3,(2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x))*(x i-y i)^2 := by
        change (2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x))*(∑ i : Ix3,(x i-y i)^2)=_
        rw [Finset.mul_sum]
      rw [E]
      exact Finset.sum_congr rfl (fun i _=>by
        change (y i-x i)*(-2*a*(x i-y i)*Real.exp (-a*restMassLapseBarrierRadiusSquared y x))=
          (2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x))*(x i-y i)^2
        ring)

#print axioms rest_mass_lapse_actual_radial_written_barrier_operator
#print axioms rest_mass_lapse_actual_radial_barrier_annulus_operator_positive
#print axioms rest_mass_lapse_actual_radial_barrier_inward_direction
end
end EMClassification.Tod3.RestHarmonic
