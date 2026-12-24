import integration_tod3.StationaryActualPolarizedStress

/-! The exact polarized Einstein stress in the actual physical
frame equals the B=dζ source in the angular Ricci equation.
The factor two in B=2 Re ℱ₂ is retained in both slots. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
open Tod4
open StationaryRicci (innerMixed fullInner raise)
noncomputable section

theorem actual_real_polar_slot (g F K : R4) (b c : Ix) :
    polarRealPoint g F K b c=
      innerMixed (fun i j=>(g⁻¹ : R4) i j) (fun i j=>F i j) (fun i j=>K i j) b c+
      innerMixed (fun i j=>(g⁻¹ : R4) i j) (fun i j=>K i j) (fun i j=>F i j) b c-
        fullInner (fun i j=>(g⁻¹ : R4) i j) (fun i j=>K i j) (fun i j=>F i j)/2*g b c := by
  let G : R4 := (g⁻¹ : R4)
  have E (F K : R4) : (F*G*K.transpose) b c=
      innerMixed (fun i j=>G i j) (fun i j=>F i j) (fun i j=>K i j) b c := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,innerMixed,raise,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have Etr : matrixFrobeniusRead (G*F*G.transpose) K=
        fullInner (fun i j=>G i j) (fun i j=>K i j) (fun i j=>F i j) := by
    change (∑ i,∑ j,K i j*(G*F*G.transpose) i j)=_
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,fullInner,raise,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    ring
  change (F*G*K.transpose+K*G*F.transpose-(matrixFrobeniusRead (G*F*G.transpose) K/2) • g) b c=_
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,E,Etr]
  rfl

theorem actual_Hermitian_true_symmetric
    (g J : R4) (P Q : Two) (e k : Electric)
    (hg : IsUnit g.det) (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hP : P=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual e))
    (hQ : Q=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual k)) :
    sourcePairMatrix g⁻¹ P Q=sourcePairMatrix g⁻¹ Q P := by
  have hη : IsUnit ηLorentzFour.det := by rw [ηLorentzFour_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hInv := actualInverseMetric_congruence ηLorentzFour g J hη hg hJ hMet
  have S : sourcePairMatrix ηLorentzFour⁻¹ (selfDual e) (selfDual k)=
      sourcePairMatrix ηLorentzFour⁻¹ (selfDual k) (selfDual e) := by
    ext b c
    simp only [actual_sourcePairMatrix_read,actual_lorentz_normal_inverse,actual_Hermitian_diagonal_read]
    exact actual_Hermitian_stress_symm e k b c
  rw [hP,hQ,actual_Hermitian_covariance ηLorentzFour⁻¹ g⁻¹ J (selfDual e) (selfDual k) hInv,
    actual_Hermitian_covariance ηLorentzFour⁻¹ g⁻¹ J (selfDual k) (selfDual e) hInv,S]

theorem actual_angular_Ricci_matches_polar_stress
    (g J : R4) (P Q : Two) (e k : Electric) (B K : RInv) (b c : Ix)
    (hg : IsUnit g.det) (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hP : P=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual e))
    (hQ : Q=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual k))
    (hK : ∀ i j,(P i j).re=K i j) (hB : ∀ i j,B i j=2*(Q i j).re) :
    let G : RInv := fun i j=>(g⁻¹ : R4) i j;
    -(innerMixed G K B b c+innerMixed G K B c b)/2+fullInner G K B/4*g b c =
      -sourcePair G P Q b c := by
  let G : RInv := fun i j=>(g⁻¹ : R4) i j
  have hS := actual_Hermitian_true_symmetric g J P Q e k hg hJ hMet hP hQ
  have hpol := actual_Hermitian_true_polarized g J Q P k e hg hJ hMet hQ hP
  have hEq := congrArg (fun M : R4=>M b c) (hS.trans hpol)
  have fP (i j : Ix) : complexReMatrix P i j=K i j := hK i j
  have fQ (i j : Ix) : complexReMatrix Q i j=B i j/2 := by
    change (Q i j).re=B i j/2
    rw [hB]
    ring
  have sym : ∀ i j,G i j=G j i := by
    have e : g.transpose=g := by
      rw [hMet,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,actual_lorentz_normal_matrix,
        Matrix.diagonal_transpose,mul_assoc]
    have e' : (g⁻¹ : R4).transpose=g⁻¹ := by rw [Matrix.transpose_nonsing_inv,e]
    intro i j
    exact congrArg (fun M : R4=>M j i) e'
  have transfer (i j : Ix) : innerMixed G B K i j=innerMixed G K B j i := by
    unfold innerMixed
    rw [←StationaryRicci.raised_pair_swap G (B i) (K j) sym]
    apply Finset.sum_congr rfl; intro a _
    exact mul_comm _ _
  have left (i j : Ix) : innerMixed G (fun a b=>B a b/2) K i j=innerMixed G B K i j/2 := by
    unfold innerMixed
    rw [←StationaryRicci.tod_sum_div]
    apply Finset.sum_congr rfl; intro a _
    ring
  have scaled (v : Ix→ℝ) (a : Ix) :
      raise G (fun i=>v i/2) a=raise G v a/2 := by
    unfold raise
    rw [←StationaryRicci.tod_sum_div]
    apply Finset.sum_congr rfl; intro j _
    ring
  have right (i j : Ix) : innerMixed G K (fun a b=>B a b/2) i j=innerMixed G K B i j/2 := by
    unfold innerMixed
    simp only [scaled]
    rw [←StationaryRicci.tod_sum_div]
    apply Finset.sum_congr rfl; intro a _
    ring
  have trace : fullInner G K (fun a b=>B a b/2)=fullInner G K B/2 := by
    unfold fullInner
    simp only [scaled,← StationaryRicci.tod_sum_div]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have e : (∑ a,G i a*(raise G (B a) j/2))=(∑ a,G i a*raise G (B a) j)/2 := by
      rw [←StationaryRicci.tod_sum_div]
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [e]
    ring
  simp only [actual_sourcePairMatrix_read,actual_real_polar_slot,fP,fQ] at hEq
  change sourcePair G P Q b c=innerMixed G (fun a b=>B a b/2) K b c+
    innerMixed G K (fun a b=>B a b/2) b c-fullInner G K (fun a b=>B a b/2)/2*g b c at hEq
  rw [left,right,trace,transfer] at hEq
  change _= -sourcePair G P Q b c
  rw [hEq]
  ring

#print axioms actual_real_polar_slot
#print axioms actual_Hermitian_true_symmetric
#print axioms actual_angular_Ricci_matches_polar_stress
end
end EMClassification.Tod3.StationaryTransform

