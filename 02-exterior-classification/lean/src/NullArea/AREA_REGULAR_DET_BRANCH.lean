import NULL_AREA_REGULAR_BRANCH_R2
import Mathlib.LinearAlgebra.Determinant

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem rayFlux_det_exists_equiv (D : E →L[ℝ] E) (hD : D.det ≠ 0) :
    ∃ B : E ≃L[ℝ] E, B.toContinuousLinearMap = D := by
  have h : IsUnit D.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD)
  obtain ⟨u,hu⟩ := h
  let g := ((u⁻¹ : (E →ₗ[ℝ] E)ˣ) : E →ₗ[ℝ] E)
  have hleft : LeftInverse g D := by
    intro x
    have hh := LinearMap.congr_fun u.inv_mul x
    change g (((u : E →ₗ[ℝ] E)) x) = x at hh
    rw [hu] at hh
    exact hh
  have hright : RightInverse g D := by
    intro x
    have hh := LinearMap.congr_fun u.mul_inv x
    change ((u : E →ₗ[ℝ] E)) (g x) = x at hh
    rw [hu] at hh
    exact hh
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hleft.injective,hright.surjective⟩).toContinuousLinearEquiv,rfl⟩

theorem rayFlux_regular_branch_of_det [CompleteSpace E] {f : E → E} {q : E → ℝ}
    {x : E} (hf : ContDiffAt ℝ (1+1) f x) (hq : ContDiffAt ℝ (1+1) q x)
    (hdet : (fderiv ℝ f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ f x ∈ e.target ∧
      (e : E → E) = f ∧ ContDiffAt ℝ (1+1) (q ∘ e.symm) (f x) := by
  obtain ⟨B,hB⟩ := rayFlux_det_exists_equiv (fderiv ℝ f x) hdet
  exact rayFlux_regular_projection_branch hf (hB.symm ▸ (hf.differentiableAt (by decide)).hasFDerivAt) hq

end
end EMClassification
#print axioms EMClassification.rayFlux_det_exists_equiv
#print axioms EMClassification.rayFlux_regular_branch_of_det
