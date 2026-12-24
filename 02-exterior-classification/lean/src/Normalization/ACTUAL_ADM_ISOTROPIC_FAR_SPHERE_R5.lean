import TOD4_SCHAUDER_NEWTON_ACTUAL_RAY_POLE_R6
import integration_tod3.StationaryActualCoordinateJets
import integration_tod3.RestNewtonActualGradientMoments

/-! Original C30R rest-end ADM readout. The spherical measure is
the true Euclidean unit-sphere measure of total area 4π, and
the three derivatives are the original actual far chart derivatives. -/
namespace EMClassification
open Set Filter MeasureTheory Tod4
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

abbrev NormADMUnitSphere := Metric.sphere (0:SpaceModel) 1

def normOriginalADMJet
    (h:SpaceModel→Matrix Ix3 Ix3 ℝ) (r:ℝ) (n:NormADMUnitSphere)
    (k i j:Ix3) : ℝ :=
  r^2*fderiv ℝ (fun x=>h x i j) (r • n.val) (endUnitAxis k)

def normOriginalADMNormalFlux
    (U:NormADMUnitSphere→Ix3→Ix3→Ix3→ℝ) (n:NormADMUnitSphere) : ℝ :=
  ∑ i:Ix3,n.val i*(∑ j:Ix3,(U n j i j-U n i j j))

def normOriginalADMSphereMass
    (h:SpaceModel→Matrix Ix3 Ix3 ℝ) (r:ℝ) : ℝ :=
  (∫ n,normOriginalADMNormalFlux (normOriginalADMJet h r) n
    ∂(volume : Measure SpaceModel).toSphere)/(16*Real.pi)

def normADMIsotropicMonopoleJet (B:ℝ)
    (n:NormADMUnitSphere) (k i j:Ix3) : ℝ :=
  -B*n.val k*(if i=j then 1 else 0)

theorem norm_actual_ADM_isotropic_monopole_flux (B:ℝ) (n:NormADMUnitSphere) :
    normOriginalADMNormalFlux (normADMIsotropicMonopoleJet B) n=2*B := by
  have R : ‖n.val‖=1 := by
    have Z:=n.property
    exact (by simpa only [Metric.mem_sphere,dist_zero_right] using Z)
  have N : (∑ i:Ix3,(n.val i)^2)=1 := by
    rw [←EuclideanSpace.real_norm_sq_eq,R,one_pow]
  have J (i:Ix3) : (∑ j:Ix3,(normADMIsotropicMonopoleJet B n j i j-
      normADMIsotropicMonopoleJet B n i j j))=2*B*n.val i := by
    rw [Finset.sum_sub_distrib]
    have A : (∑ j:Ix3,normADMIsotropicMonopoleJet B n j i j)= -B*n.val i := by
      rw [Finset.sum_eq_single i]
      · simp [normADMIsotropicMonopoleJet]
      · intro j _ hj
        simp [normADMIsotropicMonopoleJet,Ne.symm hj]
      · exact fun H=>(H (Finset.mem_univ _)).elim
    rw [A]
    simp [normADMIsotropicMonopoleJet]
    ring
  unfold normOriginalADMNormalFlux
  simp_rw [J]
  have E : (∑ i:Ix3,n.val i*(2*B*n.val i))=(2*B)*(∑ i:Ix3,(n.val i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw [E,N,mul_one]

theorem norm_actual_ADM_uniform_jet_error_to_sphere_mass
    (h:SpaceModel→Matrix Ix3 Ix3 ℝ) (r B ε:ℝ)
    (U:∀n:NormADMUnitSphere,∀ k i j:Ix3,
      |normOriginalADMJet h r n k i j-normADMIsotropicMonopoleJet B n k i j|≤ε)
    (I:Integrable (normOriginalADMNormalFlux (normOriginalADMJet h r))
      (volume : Measure SpaceModel).toSphere) :
    |normOriginalADMSphereMass h r-B/2|≤(9/2)*ε := by
  let μ := (volume : Measure SpaceModel).toSphere
  let F := normOriginalADMNormalFlux (normOriginalADMJet h r)
  let J := fun (n:NormADMUnitSphere) (k i j:Ix3)=>
    normOriginalADMJet h r n k i j-normADMIsotropicMonopoleJet B n k i j
  have diff (n:NormADMUnitSphere) : F n-2*B=normOriginalADMNormalFlux J n := by
    rw [←norm_actual_ADM_isotropic_monopole_flux B n]
    unfold F normOriginalADMNormalFlux J
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  have E (n:NormADMUnitSphere) : |F n-2*B|≤18*ε := by
    rw [diff]
    unfold normOriginalADMNormalFlux
    have R : ‖n.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using n.property
    have N (i:Ix3) : |n.val i|≤1 := (actualNewton_coordinate_abs_le_norm n.val i).trans_eq R
    have L (i:Ix3) : |∑ j:Ix3,(J n j i j-J n i j j)|≤6*ε := by
      calc
        _≤ ∑ j:Ix3,|J n j i j-J n i j j| := by
          simpa only [Real.norm_eq_abs] using (norm_sum_le (s:=Finset.univ) (f:=fun j:Ix3=>J n j i j-J n i j j))
        _≤ ∑ _j:Ix3,2*ε := Finset.sum_le_sum fun j _=>
          (abs_sub _ _).trans (by linarith only [U n j i j,U n i j j])
        _=_ := by simp;ring
    calc
      _≤ ∑ i:Ix3,|n.val i*(∑ j:Ix3,(J n j i j-J n i j j))| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (s:=Finset.univ) (f:=fun i:Ix3=>n.val i*(∑ j:Ix3,(J n j i j-J n i j j))))
      _≤ ∑ _i:Ix3,6*ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_mul (N i) (L i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _=_ := by simp;ring
  have K : Integrable (fun n=>F n-2*B) μ := I.sub (integrable_const _)
  have W : |∫ n,(F n-2*B) ∂μ|≤18*ε*(4*Real.pi) := calc
    _≤ ∫ n,|F n-2*B| ∂μ := abs_integral_le_integral_abs
    _≤ ∫ _n:NormADMUnitSphere,18*ε ∂μ := integral_mono K.abs (integrable_const _) E
    _=_ := by rw [integral_const,smul_eq_mul,actualNewton_sphere_area];ring
  have J0 : (∫ n,(F n-2*B) ∂μ)=(∫ n,F n ∂μ)-(2*B)*(4*Real.pi) := by
    rw [integral_sub I (integrable_const _),integral_const,smul_eq_mul,actualNewton_sphere_area]
    ring
  have π0 : 0<Real.pi := Real.pi_pos
  change |(∫ n,F n ∂μ)/(16*Real.pi)-B/2|≤_
  rw [show (∫ n,F n ∂μ)/(16*Real.pi)-B/2=
    ((∫ n,F n ∂μ)-(2*B)*(4*Real.pi))/(16*Real.pi) by
      field_simp [π0.ne'];ring,←J0,abs_div,abs_of_pos (by positivity : 0<16*Real.pi)]
  exact (div_le_iff₀ (by positivity : 0<16*Real.pi)).2 (W.trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_actual_ADM_isotropic_monopole_flux
#print axioms EMClassification.norm_actual_ADM_uniform_jet_error_to_sphere_mass