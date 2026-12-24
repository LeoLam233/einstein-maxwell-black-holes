import integration_tod3.RestActualLapseActualInverseElliptic

/-! No pointwise normal-derivative trace is needed for the signed
inner lapse flux. The pointwise Young estimates below use the same
inverse spatial metric as the true lapse energy, without an
auxiliary comparison metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassNativeLapseInversePair (A : Matrix Ix3 Ix3 ℝ) (a b : Ix3→ℝ) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,A i j*a i*b j

theorem rest_mass_actual_inverse_pair_symm (A : Matrix Ix3 Ix3 ℝ)
    (S : ∀ i j,A i j=A j i) (a b : Ix3→ℝ) :
    restMassNativeLapseInversePair A a b=restMassNativeLapseInversePair A b a := by
  unfold restMassNativeLapseInversePair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by rw [S j i]; ring))

theorem rest_mass_actual_inverse_quadratic_expansion (A : Matrix Ix3 Ix3 ℝ)
    (S : ∀ i j,A i j=A j i) (a b : Ix3→ℝ) (r t : ℝ) :
    spinPhysicalQuadratic A (fun i=>r*a i+t*b i)=
      r^2*spinPhysicalQuadratic A a+2*r*t*restMassNativeLapseInversePair A a b+
        t^2*spinPhysicalQuadratic A b := by
  have E : spinPhysicalQuadratic A (fun i=>r*a i+t*b i)=
      r^2*spinPhysicalQuadratic A a+r*t*restMassNativeLapseInversePair A a b+
        r*t*restMassNativeLapseInversePair A b a+t^2*spinPhysicalQuadratic A b := by
    simp only [spinPhysicalQuadratic,restMassNativeLapseInversePair,Fin.sum_univ_three]
    ring
  rw [rest_mass_actual_inverse_pair_symm A S b a] at E
  rw [E]
  ring

theorem rest_mass_actual_inverse_pair_young (A : Matrix Ix3 Ix3 ℝ)
    (S : ∀ i j,A i j=A j i) (P : ∀ v : Ix3→ℝ,0≤spinPhysicalQuadratic A v)
    (a b : Ix3→ℝ) (r t : ℝ) :
    |r*t*restMassNativeLapseInversePair A a b|≤
      (r^2*spinPhysicalQuadratic A a+t^2*spinPhysicalQuadratic A b)/2 := by
  have H := P (fun i=>r*a i+t*b i)
  have G := P (fun i=>r*a i+(-t)*b i)
  rw [rest_mass_actual_inverse_quadratic_expansion A S] at H G
  apply abs_le.mpr
  constructor
  · linarith only [H]
  · simp only [neg_sq] at G
    linarith only [G]

theorem rest_mass_actual_inverse_pair_caccioppoli_pointwise (A : Matrix Ix3 Ix3 ℝ)
    (S : ∀ i j,A i j=A j i) (P : ∀ v : Ix3→ℝ,0≤spinPhysicalQuadratic A v)
    (a b : Ix3→ℝ) (r t : ℝ) :
    2*|r*t*restMassNativeLapseInversePair A a b|≤
      r^2*spinPhysicalQuadratic A a/2+2*t^2*spinPhysicalQuadratic A b := by
  have H := rest_mass_actual_inverse_pair_young A S P a b r (2*t)
  have E : r*(2*t)*restMassNativeLapseInversePair A a b=2*(r*t*restMassNativeLapseInversePair A a b) := by ring
  rw [E,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  nlinarith only [H]

#print axioms rest_mass_actual_inverse_pair_symm
#print axioms rest_mass_actual_inverse_quadratic_expansion
#print axioms rest_mass_actual_inverse_pair_young
#print axioms rest_mass_actual_inverse_pair_caccioppoli_pointwise
end
end EMClassification.Tod3.RestHarmonic
