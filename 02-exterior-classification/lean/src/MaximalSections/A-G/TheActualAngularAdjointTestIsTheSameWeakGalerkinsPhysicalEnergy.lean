import C30RTod5TheActualEuclideanAngleWeakEquationMakesItsSamePhysicalDensitySmoothR3
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open Tod3.Recovery
noncomputable section
set_option autoImplicit false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "∂" => c30rTod5EuclideanAngularDerivative

private theorem trueAngleDirectionalSmooth (u : E₂→ℝ) (s : ContDiff ℝ ∞ u) (i : Fin 2) :
    ContDiff ℝ ∞ (∂ i u) := by
  change ContDiff ℝ ∞ (fun x=>fderiv ℝ u x (knActualAngularAxis i))
  exact (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem continuous_weight_preserves_compact_angular_support
    (u f : E₂→ℝ) (k : HasCompactSupport f) :
    HasCompactSupport (fun z=>u z*f z) := by
  apply k.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro z Z
  apply subset_tsupport f
  intro zero
  exact Z (show u z*f z=0 by rw [show f z=0 from zero,mul_zero])

private theorem actualAngleCompactIntegrationByParts (i : Fin 2)
    (u q : E₂→ℝ) (U : ContDiff ℝ ∞ u) (Q : ContDiff ℝ ∞ q)
    (k : HasCompactSupport q) :
    (∫ y,u y*∂ i q y)= -(∫ y,∂ i u y*q y) := by
  let v := knActualAngularAxis i
  have dk : HasCompactSupport (∂ i q) := k.fderiv_apply ℝ v
  have ua : Integrable (fun z=>u z*∂ i q z) :=
    (U.continuous.mul (trueAngleDirectionalSmooth q Q i).continuous).integrable_of_hasCompactSupport
      (continuous_weight_preserves_compact_angular_support _ _ dk)
  have ub : Integrable (fun z=>∂ i u z*q z) :=
    ((trueAngleDirectionalSmooth u U i).continuous.mul Q.continuous).integrable_of_hasCompactSupport
      (continuous_weight_preserves_compact_angular_support _ _ k)
  have uq : Integrable (fun z=>u z*q z) :=
    (U.continuous.mul Q.continuous).integrable_of_hasCompactSupport
      (continuous_weight_preserves_compact_angular_support _ _ k)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=(volume : Measure E₂)) (B:=ContinuousLinearMap.mul ℝ ℝ)
    (f:=u) (f':=∂ i u) (g:=q) (g':=∂ i q) (v:=v)
    ub ua uq
    (fun x _=>(U.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
    (fun x _=>(Q.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)

/-- With the actual angular area density already written into \(a,b\),
the physical weak energy is exactly the negative adjoint test used for
the L² limit. In particular it vanishes on the smooth trials exactly
when the original local weak identity does; the artificial edges of a
coordinate room contribute nothing. -/
theorem c30rTod5_the_same_physical_compact_angular_test_transposes_its_actual_energy_for_the_original_weak_density
    (a : Fin 2→Fin 2→E₂→ℝ) (b : Fin 2→E₂→ℝ)
    (A : ∀ i j,ContDiff ℝ ∞ (a i j)) (B : ∀ i,ContDiff ℝ ∞ (b i))
    (u p : E₂→ℝ) (U : ContDiff ℝ ∞ u) (P : ContDiff ℝ ∞ p)
    (pk : HasCompactSupport p) :
    (∫ z,c30rTod5EuclideanAngularWeakOperator a b p z*u z)=
      -(∫ z,(∑ i,∑ j,∂ i u z*(a i j z*∂ j p z))+
         ∑ i,∂ i p z*(b i z*u z)) := by
  classical
  let q := fun i j z=>a i j z*∂ j p z
  have qS (i j : Fin 2) : ContDiff ℝ ∞ (q i j) := (A i j).mul (trueAngleDirectionalSmooth p P j)
  have qK (i j : Fin 2) : HasCompactSupport (q i j) :=
    continuous_weight_preserves_compact_angular_support _ _ (pk.fderiv_apply ℝ (knActualAngularAxis j))
  let f := fun i j z=>u z*∂ i (q i j) z
  let g := fun i j z=>∂ i u z*q i j z
  let h := fun i z=>∂ i p z*(b i z*u z)
  have iF (i j : Fin 2) : Integrable (f i j) :=
    (U.continuous.mul (trueAngleDirectionalSmooth _ (qS i j) i).continuous).integrable_of_hasCompactSupport
      (continuous_weight_preserves_compact_angular_support _ _ ((qK i j).fderiv_apply ℝ (knActualAngularAxis i)))
  have iG (i j : Fin 2) : Integrable (g i j) :=
    ((trueAngleDirectionalSmooth u U i).continuous.mul (qS i j).continuous).integrable_of_hasCompactSupport
      (continuous_weight_preserves_compact_angular_support _ _ (qK i j))
  have iH (i : Fin 2) : Integrable (h i) := by
    let w := fun z=>b i z*u z
    have W : Integrable (fun z=>w z*∂ i p z) :=
      (((B i).mul U).continuous.mul (trueAngleDirectionalSmooth _ P i).continuous).integrable_of_hasCompactSupport
        (continuous_weight_preserves_compact_angular_support _ _ (pk.fderiv_apply ℝ (knActualAngularAxis i)))
    simpa only [h,w,mul_comm] using W
  have fm : (fun z=>c30rTod5EuclideanAngularWeakOperator a b p z*u z)=
      (fun z=>(∑ i,∑ j,f i j z)-∑ i,h i z) := by
    funext z
    simp only [c30rTod5EuclideanAngularWeakOperator,f,h,q,sub_mul,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have row (i j : Fin 2) : (∫ z,f i j z)= -(∫ z,g i j z) :=
    actualAngleCompactIntegrationByParts i u (q i j) U (qS i j) (qK i j)
  have fi : Integrable (fun z=>∑ i,∑ j,f i j z) :=
    integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>iF i j))
  have gi : Integrable (fun z=>∑ i,∑ j,g i j z) :=
    integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>iG i j))
  have hi : Integrable (fun z=>∑ i,h i z) :=
    integrable_finset_sum _ (fun i _=>iH i)
  change (∫ z,c30rTod5EuclideanAngularWeakOperator a b p z*u z)= -(∫ z,(∑ i,∑ j,g i j z)+∑ i,h i z)
  rw [fm,integral_sub fi hi,integral_add gi hi]
  have val : (∫ z,∑ i,∑ j,f i j z)= -(∫ z,∑ i,∑ j,g i j z) := by
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>iF i j)),
      integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>iG i j))]
    simp_rw [integral_finset_sum _ (fun j _=>iF _ j),integral_finset_sum _ (fun j _=>iG _ j),row,Finset.sum_neg_distrib]
  rw [val]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_compact_angular_test_transposes_its_actual_energy_for_the_original_weak_density
