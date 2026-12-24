import integration_tod3.SpinActualWeakChartCutoffs

/-! The exact elliptic extension used in C30R's local Dirac squared
argument: a true symmetric uniformly positive inverse metric is
interpolated with the identity using one genuine smooth compact
cutoff. The perturbation vanishes identically at the future
periodic seams and retains a quantitative coercivity constant. The
same construction extends the original positive volume density. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function TopologicalSpace SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def chartIdentityCoefficient (i j : Fin 3) : ℝ := if i=j then 1 else 0

def writtenEllipticEnergy (A : Fin 3→Fin 3→ℝ) (v : Fin 3→ℝ) : ℝ :=
  ∑ i,∑ j,A i j*v i*v j

def writtenEllipticNorm (v : Fin 3→ℝ) : ℝ := ∑ i,v i^2

theorem identity_coefficient_energy (v : Fin 3→ℝ) :
    writtenEllipticEnergy chartIdentityCoefficient v=writtenEllipticNorm v := by
  unfold writtenEllipticEnergy writtenEllipticNorm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [chartIdentityCoefficient,pow_two]
  · intro j _ h
    have h' : i≠j := Ne.symm h
    simp [chartIdentityCoefficient,h']
  · simp

def extendedScalarElliptic (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ)
    (i j : Fin 3) (x : CubePoint) : ℝ :=
  χ x*A i j x+(1-χ x)*chartIdentityCoefficient i j

theorem extended_scalar_elliptic_read_original
    (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ) (x : CubePoint) (h : χ x=1) (i j : Fin 3) :
    extendedScalarElliptic A χ i j x=A i j x := by
  simp [extendedScalarElliptic,h]

theorem extended_scalar_elliptic_outside
    (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ) (x : CubePoint) (h : χ x=0) (i j : Fin 3) :
    extendedScalarElliptic A χ i j x=chartIdentityCoefficient i j := by
  simp [extendedScalarElliptic,h]

theorem scalar_elliptic_extension_energy
    (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ) (x : CubePoint) (v : Fin 3→ℝ) :
    writtenEllipticEnergy (fun i j=>extendedScalarElliptic A χ i j x) v =
      χ x*writtenEllipticEnergy (fun i j=>A i j x) v+(1-χ x)*writtenEllipticNorm v := by
  rw [←identity_coefficient_energy]
  unfold writtenEllipticEnergy extendedScalarElliptic
  simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem actual_scalar_elliptic_extension
    {Ω : Opens CubePoint} (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (A i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,A i j x=A j i x)
    (hχ : SmoothLocalTest Ω χ) (pχ : ∀ x,0≤χ x) (qχ : ∀ x,χ x≤1)
    (κ : ℝ) (hκ : 0<κ)
    (ell : ∀ x∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v) :
    let P := extendedScalarElliptic A χ
    (∀ i j,ContDiff ℝ ∞ (P i j)) ∧ (∀ x i j,P i j x=P j i x) ∧ 0<min κ 1 ∧
    (∀ x v,(min κ 1)*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>P i j x) v) ∧
    (∀ i j,tsupport (fun x=>P i j x-chartIdentityCoefficient i j)⊆tsupport χ) := by
  let P := extendedScalarElliptic A χ
  have idSym (i j : Fin 3) : chartIdentityCoefficient i j=chartIdentityCoefficient j i := by
    simp only [chartIdentityCoefficient,eq_comm]
  have outside {x : CubePoint} (H : x∉Ω) : χ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>H (hχ.2.2 h))
  refine ⟨fun i j=>?_,fun x i j=>?_,lt_min hκ zero_lt_one,fun x v=>?_,fun i j=>?_⟩
  · exact (smooth_local_coefficient_cutoff hχ (hA i j)).add
        ((contDiff_const.sub hχ.1).mul contDiff_const)
  · by_cases h : x∈Ω
    · simp only [extendedScalarElliptic,sym x h i j,idSym i j]
    · rw [extended_scalar_elliptic_outside A χ x (outside h) i j,
        extended_scalar_elliptic_outside A χ x (outside h) j i]
      exact idSym i j
  · have v₀ : 0≤writtenEllipticNorm v := Finset.sum_nonneg (fun i _=>sq_nonneg (v i))
    have R₁ := mul_le_mul_of_nonneg_right (min_le_left κ (1:ℝ)) v₀
    have R₂ := mul_le_mul_of_nonneg_right (min_le_right κ (1:ℝ)) v₀
    change min κ 1*writtenEllipticNorm v≤
      writtenEllipticEnergy (fun i j=>extendedScalarElliptic A χ i j x) v
    rw [scalar_elliptic_extension_energy]
    by_cases h : x∈Ω
    · calc
        _=χ x*(min κ 1*writtenEllipticNorm v)+(1-χ x)*(min κ 1*writtenEllipticNorm v) := by ring
        _≤_ := add_le_add (mul_le_mul_of_nonneg_left (R₁.trans (ell x h v)) (pχ x))
          (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using R₂) (sub_nonneg.mpr (qχ x)))
    · simpa only [outside h,zero_mul,sub_zero,one_mul,zero_add] using
        (show min κ 1*writtenEllipticNorm v≤writtenEllipticNorm v from by simpa only [one_mul] using R₂)
  · apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    have q : χ x=0 := image_eq_zero_of_notMem_tsupport h
    exact hx (by
      change extendedScalarElliptic A χ i j x-chartIdentityCoefficient i j=0
      rw [extended_scalar_elliptic_outside A χ x q,sub_self])

theorem actual_positive_density_extension
    {Ω : Opens CubePoint} (ρ χ : CubePoint→ℝ) (H : ContDiffOn ℝ ∞ ρ Ω)
    (p : ∀ x∈Ω,0<ρ x) (hχ : SmoothLocalTest Ω χ) (q₀ : ∀ x,0≤χ x) (q₁ : ∀ x,χ x≤1) :
    let f := fun x=>χ x*ρ x+(1-χ x)
    ContDiff ℝ ∞ f ∧ (∀ x,0<f x) ∧ (∀ x,χ x=1→f x=ρ x) := by
  refine ⟨(smooth_local_coefficient_cutoff hχ H).add (contDiff_const.sub hχ.1),fun x=>?_,fun x hx=>?_⟩
  · change 0<χ x*ρ x+(1-χ x)
    by_cases r : χ x=0
    · simp only [r,zero_mul,sub_zero,zero_add,zero_lt_one]
    · have X : x∈Ω := by
        by_contra hh
        apply r
        exact image_eq_zero_of_notMem_tsupport (fun h=>hh (hχ.2.2 h))
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne (q₀ x) (Ne.symm r)) (p x X))
        (sub_nonneg.mpr (q₁ x))
  · change χ x*ρ x+(1-χ x)=ρ x
    rw [hx,one_mul,sub_self,add_zero]

#print axioms actual_scalar_elliptic_extension
#print axioms actual_positive_density_extension
end
end EMClassification.Tod3.SpinWeak
