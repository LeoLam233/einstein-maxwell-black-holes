import TOD2_NORM_HARMONIC_REST_NATIVE_PERTURBATION_COST_R2
import TOD2_NORM_ACTUAL_HARMONIC_WAVE_FROM_STATIONARY_BLOCK_R5

/-! True γ divergence on the original three spatial coordinates.
The displayed perturbation has exactly the first- and second-order
rows used in the weighted contraction, with the same actual γ. -/
namespace EMClassification
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def normOriginalGammaDensity (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (x:SpaceModel) (i j:Ix3) :=
  Real.sqrt (γ x).det*((γ x)⁻¹) i j

def normOriginalGammaNativeLaplacian
    (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (u:SpaceModel→ℝ) (x:SpaceModel) :=
  (Real.sqrt (γ x).det)⁻¹*∑ i:Ix3,graphDir (endUnitAxis i)
    (fun y=>∑ j:Ix3,normOriginalGammaDensity γ y i j*graphDir (endUnitAxis j) u y) x

def normOriginalGammaNativeFirst (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (x:SpaceModel) (j:Ix3) :=
  (Real.sqrt (γ x).det)⁻¹*∑ i:Ix3,graphDir (endUnitAxis i)
    (fun y=>normOriginalGammaDensity γ y i j) x

def normOriginalGammaNativeSecondDefect (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (x:SpaceModel) :=
  (γ x)⁻¹-1

theorem norm_actual_original_gamma_divergence_native_rows
    (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (u:SpaceModel→ℝ) (x:SpaceModel)
    (N:0<(γ x).det)
    (D:∀i j:Ix3,DifferentiableAt ℝ (fun y=>normOriginalGammaDensity γ y i j) x)
    (U:∀i:Ix3,DifferentiableAt ℝ (graphDir (endUnitAxis i) u) x) :
    normOriginalGammaNativeLaplacian γ u x=
      (∑ i:Ix3,∑ j:Ix3,((γ x)⁻¹) i j*
        graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x)+
      ∑j:Ix3,normOriginalGammaNativeFirst γ x j*graphDir (endUnitAxis j) u x := by
  let ρ := Real.sqrt (γ x).det
  let P (i j:Ix3) := fun z=>normOriginalGammaDensity γ z i j
  let U₁ (j:Ix3) := graphDir (endUnitAxis j) u
  have ρ0 : ρ≠0 := (Real.sqrt_pos.2 N).ne'
  have R (i j:Ix3) : graphDir (endUnitAxis i) (fun y=>P i j y*U₁ j y) x =
      P i j x*graphDir (endUnitAxis i) (U₁ j) x+
      graphDir (endUnitAxis i) (P i j) x*U₁ j x := by
    have PD : DifferentiableAt ℝ (P i j) x := D i j
    have UD : DifferentiableAt ℝ (U₁ j) x := U j
    have E := (PD.hasFDerivAt.mul UD.hasFDerivAt).fderiv
    unfold graphDir
    change (fderiv ℝ (P i j * U₁ j) x) (endUnitAxis i)=_
    rw [E]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have sum (i:Ix3) : graphDir (endUnitAxis i) (fun y=>∑ j:Ix3,P i j y*U₁ j y) x =
      ∑ j:Ix3,graphDir (endUnitAxis i) (fun y=>P i j y*U₁ j y) x := by
    unfold graphDir
    have Q (j:Ix3) (_:j∈(Finset.univ : Finset Ix3)) :
        DifferentiableAt ℝ (fun y=>P i j y*U₁ j y) x := (D i j).mul (U j)
    rw [fderiv_fun_sum Q,_root_.sum_apply]
  change ρ⁻¹*∑ i:Ix3,graphDir (endUnitAxis i) (fun y=>∑ j:Ix3,P i j y*U₁ j y) x=_
  simp_rw [sum,R,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ρ⁻¹*(ρ*((γ x)⁻¹) i j*graphDir (endUnitAxis i) (U₁ j) x)=_
    change ρ⁻¹*(ρ*((γ x)⁻¹) i j*graphDir (endUnitAxis i) (U₁ j) x)=
      ((γ x)⁻¹) i j*graphDir (endUnitAxis i) (U₁ j) x
    field_simp [ρ0]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold normOriginalGammaNativeFirst
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rfl

theorem norm_actual_original_gamma_native_perturbation_is_same_operator
    (γ:SpaceModel→Matrix Ix3 Ix3 ℝ) (u:SpaceModel→ℝ) (x:SpaceModel)
    (N:0<(γ x).det)
    (D:∀i j:Ix3,DifferentiableAt ℝ (fun y=>normOriginalGammaDensity γ y i j) x)
    (U:∀i:Ix3,DifferentiableAt ℝ (graphDir (endUnitAxis i) u) x) :
    normOriginalGammaNativeLaplacian γ u x=
      graphNewtonScalarLaplace u x+
        normOriginalHarmonicPerturbation (normOriginalGammaNativeSecondDefect γ)
          (normOriginalGammaNativeFirst γ) u x := by
  rw [norm_actual_original_gamma_divergence_native_rows γ u x N D U]
  unfold normOriginalHarmonicPerturbation normOriginalGammaNativeSecondDefect graphNewtonScalarLaplace
  rw [←Finset.univ_product_univ,Finset.sum_product]
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have J (i:Ix3) : (∑ j:Ix3,(1:Matrix Ix3 Ix3 ℝ) i j*
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x) =
      graphDir (endUnitAxis i) (graphDir (endUnitAxis i) u) x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  simp only [J]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_original_gamma_divergence_native_rows
#print axioms EMClassification.norm_actual_original_gamma_native_perturbation_is_same_operator
