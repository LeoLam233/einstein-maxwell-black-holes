import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonGeneratorCovectorDerivative (G : Cov2)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ) (y u v : SpaceTimeModel) : ℝ :=
  fderiv ℝ lam y u v - lam y (chartGamma G y u v)

theorem horizon_generator_frame_covector_constraint_derivative
    (G : Cov2) (γ L E : ℝ → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ) (s : ℝ)
    (hγ : HasDerivAt γ (L s) s)
    (hE : DifferentiableAt ℝ E s) (hlam : DifferentiableAt ℝ lam (γ s))
    (hOne : lam (γ s) (L s) = 1)
    (hFrame : deriv E s + chartGamma G (γ s) (L s) (E s) =
      -(horizonGeneratorCovectorDerivative G lam (γ s) (L s) (E s)) • L s) :
    HasDerivAt (fun t => lam (γ t) (E t)) 0 s := by
  have hlam' := hlam.hasFDerivAt.comp_hasDerivAt s hγ
  have h := hlam'.clm_apply hE.hasDerivAt
  change HasDerivAt (fun t => lam (γ t) (E t))
    (fderiv ℝ lam (γ s) (L s) (E s) + lam (γ s) (deriv E s)) s at h
  have he :=
 congrArg (fun w => lam (γ s) w) hFrame
  simp only [map_add,map_smul,smul_eq_mul,hOne,mul_one,horizonGeneratorCovectorDerivative] at he
  have hz : fderiv ℝ lam (γ s) (L s) (E s) + lam (γ s) (deriv E s) = 0 := by
    linarith only [he]
  rwa [hz] at h

theorem horizon_generator_frame_covector_constraint_preserved
    (G : Cov2) (γ L E : ℝ → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ) (a b : ℝ) (hab : a≤b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (L t) t)
    (hE : ∀ t ∈ Icc a b, DifferentiableAt ℝ E t)
    (hlam : ∀ t ∈ Icc a b, DifferentiableAt ℝ lam (γ t))
    (hOne : ∀ t ∈ Icc a b, lam (γ t) (L t) = 1)
    (hFrame : ∀ t ∈ Icc a b, deriv E t + chartGamma G (γ t) (L t) (E t) =
      -(horizonGeneratorCovectorDerivative G lam (γ t) (L t) (E t)) • L t)
    (h0 : lam (γ a) (E a) = 0) :
    lam (γ b) (E b) = 0 := by
  rw [← h0]
  exact horizon_generator_scalar_constant_from_zero_deriv _ a b hab
    (fun t ht => horizon_generator_frame_covector_constraint_derivative G γ L E lam t
      (hγ t ht) (hE t ht) (hlam t ht) (hOne t ht) (hFrame t ht))

end
end EMClassification
#print axioms EMClassification.horizon_generator_frame_covector_constraint_preserved
