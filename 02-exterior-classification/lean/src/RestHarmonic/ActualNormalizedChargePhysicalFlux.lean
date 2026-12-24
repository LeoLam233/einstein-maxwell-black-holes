import integration_tod3.RestActualChargePhaseStationaryChart
import integration_tod3.RestActualUnitMassStationaryChart
import integration_tod3.RestActualOriginalPhysicalCharge

/-! Exact physical charges on the same genuinely oriented sphere, before
and after the positive mass dilation and the single unit Maxwell phase.
The electric result is the nonnegative beta and the magnetic result zero
on every corresponding real far cut, not only for an asymptotic potential. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

theorem rest_mass_actual_oriented_charge_density_reads_linear_physical_pair
    (B F P : Cov2) (τ σ r u v : ℝ)
    (h : ∀ n : GraphUnitSphere,∀ i j,
      let x := restTimeWrittenSlice τ (restActualFarSpherePoint r n)
      P x i j=u*B x i j+v*F x i j) (n : GraphUnitSphere) :
    restActualPhysicalOrientedFarDensity P τ σ r n=
      u*restActualPhysicalOrientedFarDensity B τ σ r n+
        v*restActualPhysicalOrientedFarDensity F τ σ r n := by
  have Q (i : Ix3) :
      restActualCyclicSpatial P (restTimeWrittenSlice τ (restActualFarSpherePoint r n)) i=
      u*restActualCyclicSpatial B (restTimeWrittenSlice τ (restActualFarSpherePoint r n)) i+
        v*restActualCyclicSpatial F (restTimeWrittenSlice τ (restActualFarSpherePoint r n)) i := by
    fin_cases i
    · exact h n 2 3
    · exact h n 3 1
    · exact h n 1 2
  unfold restActualPhysicalOrientedFarDensity restActualWeightedOrientedCyclic
  simp only [Q,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem rest_mass_actual_oriented_spherical_charge_reads_linear_physical_pair
    (B F P : Cov2) (τ σ r u v : ℝ)
    (IB : Integrable (restActualPhysicalOrientedFarDensity B τ σ r) (volume : Measure SpaceModel).toSphere)
    (IF : Integrable (restActualPhysicalOrientedFarDensity F τ σ r) (volume : Measure SpaceModel).toSphere)
    (h : ∀ n : GraphUnitSphere,∀ i j,
      let x := restTimeWrittenSlice τ (restActualFarSpherePoint r n)
      P x i j=u*B x i j+v*F x i j) :
    restActualPhysicalOrientedFarSphericalAverage P τ σ r=
      u*restActualPhysicalOrientedFarSphericalAverage B τ σ r+
        v*restActualPhysicalOrientedFarSphericalAverage F τ σ r := by
  unfold restActualPhysicalOrientedFarSphericalAverage restActualSphereNormalizedAverage
  have D := funext (rest_mass_actual_oriented_charge_density_reads_linear_physical_pair B F P τ σ r u v h)
  rw [D,integral_add (IB.const_mul u) (IF.const_mul v),integral_const_mul,integral_const_mul]
  ring

theorem rest_mass_actual_charge_phase_is_exact_on_same_oriented_far_sphere
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ S : ℝ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (q : ℂ) (q0 : Complex.normSq q=1) (r : ℝ) (rS : S<r) (r0 : 0<r) :
    let Q (b : Bool) := restActualPhysicalOrientedFarSphericalAverage (C.twoForm b) τ C.orientation r
    let C' := C.toActualChargePhase q q0
    let Q' (b : Bool) := restActualPhysicalOrientedFarSphericalAverage (C'.twoForm b) τ C'.orientation r
    ((Q' true:ℂ)-Complex.I*(Q' false:ℂ))=q*((Q true:ℂ)-Complex.I*(Q false:ℂ)) := by
  intro Q C' Q'
  let F := C.twoForm false
  let B := C.twoForm true
  have IB := rest_actual_same_physical_charge_integrable_on_every_far_sphere C τ S tail true r rS r0
  have IF := rest_actual_same_physical_charge_integrable_on_every_far_sphere C τ S tail false r rS r0
  have tailN (n : GraphUnitSphere) : restTimeWrittenSlice τ (restActualFarSpherePoint r n)∈V := by
    apply tail
    rw [rest_actual_farSpherePoint_norm r r0.le]
    exact rS
  have fe : Q' false=q.re*Q false+(-q.im)*Q true := by
    apply rest_mass_actual_oriented_spherical_charge_reads_linear_physical_pair F B _ τ C.orientation r _ _ IF IB
    intro n i j
    change q.re*F _ i j-q.im*B _ i j=q.re*F _ i j+(-q.im)*B _ i j
    ring
  have be : Q' true=q.re*Q true+q.im*Q false := by
    apply rest_mass_actual_oriented_spherical_charge_reads_linear_physical_pair B F _ τ C.orientation r _ _ IB IF
    intro n i j
    let z := restTimeWrittenSlice τ (restActualFarSpherePoint r n)
    have E := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) (rest_mass_actual_phase_true_signed_Hodge C q z (tailN n))
    change (restWrittenSignedDual C.orientation C.metric
      (restActualChargePhaseField q C.orientation C.metric C.faraday) z) i j=_
    exact E.trans (by change q.im*F z i j+q.re*B z i j=_; ring)
  rw [fe,be]
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,sub_zero,one_mul] <;> ring

theorem rest_mass_actual_unit_mass_charge_is_exact_on_corresponding_sphere
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ r m : ℝ) (m0 : 0<m) (b : Bool) :
    let C' := C.toActualMassUnits m m0
    restActualPhysicalOrientedFarSphericalAverage (C'.twoForm b) (τ/m) C'.orientation r=
      m⁻¹*restActualPhysicalOrientedFarSphericalAverage (C.twoForm b) τ C.orientation (m*r) := by
  intro C'
  let D := restActualMassCoordinateDilation m
  have U (z : SpaceTimeModel) :
      C'.twoForm b z=m • C.twoForm b (D z) := by
    cases b
    · rfl
    · exact rest_mass_actual_dilated_same_signed_dual m C.orientation C.metric C.faraday z
  have W (n : GraphUnitSphere) :
      D (restTimeWrittenSlice (τ/m) (restActualFarSpherePoint r n))=
        restTimeWrittenSlice τ (restActualFarSpherePoint (m*r) n) := by
    rw [rest_mass_actual_dilation_of_real_slice m τ m0.ne']
    unfold restActualFarSpherePoint
    rw [smul_smul]
  have P (n : GraphUnitSphere) (i : Ix3) :
      restActualWeightedOrientedCyclic (C'.twoForm b) (τ/m) C'.orientation r n i=
        m⁻¹*restActualWeightedOrientedCyclic (C.twoForm b) τ C.orientation (m*r) n i := by
    unfold restActualWeightedOrientedCyclic
    have o : C'.orientation=C.orientation := rfl
    rw [o]
    let z := restTimeWrittenSlice (τ/m) (restActualFarSpherePoint r n)
    have K : restActualCyclicSpatial (C'.twoForm b) z i=
        m*restActualCyclicSpatial (C.twoForm b) (D z) i := by
      fin_cases i
      · exact congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A 2 3) (U z)
      · exact congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A 3 1) (U z)
      · exact congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A 1 2) (U z)
    rw [K,show D z=restTimeWrittenSlice τ (restActualFarSpherePoint (m*r) n) from W n]
    field_simp [m0.ne']
  have E : restActualPhysicalOrientedFarDensity (C'.twoForm b) (τ/m) C'.orientation r=
      fun n=>m⁻¹*restActualPhysicalOrientedFarDensity (C.twoForm b) τ C.orientation (m*r) n := by
    funext n
    unfold restActualPhysicalOrientedFarDensity
    simp only [P,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  unfold restActualPhysicalOrientedFarSphericalAverage restActualSphereNormalizedAverage
  rw [E,integral_const_mul]
  ring

#print axioms rest_mass_actual_oriented_charge_density_reads_linear_physical_pair
#print axioms rest_mass_actual_oriented_spherical_charge_reads_linear_physical_pair
#print axioms rest_mass_actual_charge_phase_is_exact_on_same_oriented_far_sphere
#print axioms rest_mass_actual_unit_mass_charge_is_exact_on_corresponding_sphere
end
end EMClassification.Tod3.RestHarmonic
