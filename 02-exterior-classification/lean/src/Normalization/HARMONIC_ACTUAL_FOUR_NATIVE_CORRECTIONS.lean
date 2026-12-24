import TOD2_NORM_HARMONIC_ACTUAL_NATIVE_SMALL_POISSON_FIXED_POINT_R3
import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4

/-! Solve all four literal stationary scalar equations with
the *same* bounded original anchored inverse. The right
side and every physical jet refer to the exact solved source
choice. Strong enough for the downstream spatial shear. -/
namespace EMClassification
open Set Filter Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_same_native_four_linear_wave_corrections
    (a:SpaceModel→Matrix Ix3 Ix3 ℝ) (b:SpaceModel→Ix3→ℝ)
    (s:Ix4→SpaceModel→ℝ) (δ α C ε A:ℝ)
    (δ0:0<δ) (δ1:δ<1) (α0:0<α) (C0:0≤C) (ε0:0≤ε) (A0:0≤A)
    (small:24*ε*C<1)
    (aa:∀i j:Ix3,NormHarmonicSourcePrice 0 α ε (fun x=>a x i j))
    (bb:∀i:Ix3,NormHarmonicSourcePrice 1 α ε (fun x=>b x i))
    (S:∀i:Ix4,NormHarmonicSourcePrice (1+δ) α A (s i))
    (K:NormActualHarmonicAnchoredInversePrice δ α C) :
    ∃ f:Ix4→SpaceModel→ℝ,∀i,
      let u:=normActualHarmonicAnchoredNewton (f i)
      let B:=A/(1-24*ε*C)
      NormHarmonicSourcePrice (1+δ) α B (f i) ∧
      ContDiff ℝ 2 u ∧ u 0=0 ∧
      (∀x,graphNewtonScalarLaplace u x+normOriginalHarmonicPerturbation a b u x=s i x) ∧
      (∀ j:Ix3,NormHarmonicSourcePrice δ α (C*B) (graphDir (endUnitAxis j) u)) ∧
      ∀ j k:Ix3,NormHarmonicSourcePrice (1+δ) α (C*B)
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis k) u)) := by
  have M (i:Ix4) := norm_actual_harmonic_solve_native_small_Poisson_perturbation a b (s i)
    δ α C ε A δ0 δ1 α0 C0 ε0 A0 small aa bb (S i) K
  choose f F using M
  refine ⟨f,fun i=>?_⟩
  have P : 0≤A/(1-24*ε*C) := div_nonneg A0 (sub_pos.2 small).le
  have V := K (f i) (A/(1-24*ε*C)) P (F i).1
  exact ⟨(F i).1,(F i).2.1,(F i).2.2.1,(F i).2.2.2,V.2.2.1,V.2.2.2⟩

theorem norm_actual_anchored_correction_gradient_CLM_price
    (u:SpaceModel→ℝ) (δ D:ℝ) (x:SpaceModel)
    (H:∀i:Ix3,|graphDir (endUnitAxis i) u x|≤D*normHarmonicRadius x^(-δ)) :
    ‖fderiv ℝ u x‖≤D*normHarmonicRadius x^(-δ)*
      (∑j:Ix3,‖normActualEuclideanAxisProjection j‖) := by
  rw [←norm_actual_axis_covector_reads_same_CLM (fderiv ℝ u x)]
  unfold normActualAxisCovector
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (H i) (norm_nonneg _)

end
end EMClassification
#print axioms EMClassification.norm_actual_same_native_four_linear_wave_corrections
#print axioms EMClassification.norm_actual_anchored_correction_gradient_CLM_price
