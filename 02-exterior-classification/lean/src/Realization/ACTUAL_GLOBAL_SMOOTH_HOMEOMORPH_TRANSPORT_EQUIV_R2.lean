
import TOD2_REALIZATION_ACTUAL_SMOOTH_OPEN_EMBEDDING_TANGENT_EQUIV_R3

/-! The exact two directional differentials of a smooth homeomorphism
form one continuous linear equivalence, even in distinct model coordinates. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {E F H K M N:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I:ModelWithCorners ℝ E H} {J:ModelWithCorners ℝ F K}

def originalActualSmoothHomeomorphDerivativeEquiv
    (f:M≃ₜN) (F₀:ContMDiff I J ∞ f) (F₁:ContMDiff J I ∞ f.symm) (x:M) :
    E≃L[ℝ]F := by
  let A:E→L[ℝ]F:=mfderiv I J f x
  let B:F→L[ℝ]E:=mfderiv J I f.symm (f x)
  have A₀:MDifferentiableAt I J f x:=F₀.contMDiffAt.mdifferentiableAt (by simp)
  have B₀:MDifferentiableAt J I f.symm (f x):=F₁.contMDiffAt.mdifferentiableAt (by simp)
  have D : f.symm∘f=(id:M→M):=funext (fun y=>f.symm_apply_apply y)
  have L (u:E):B (A u)=u:=by
    have R:=mfderiv_comp_apply x B₀ A₀ u
    rw [D,mfderiv_id] at R
    exact R.symm
  have C : f∘f.symm=(id:N→N):=funext (fun y=>f.apply_symm_apply y)
  have R (v:F):A (B v)=v:=by
    have D₀:=mfderiv_comp_apply_of_eq (f x) A₀ B₀ (f.symm_apply_apply x) v
    rw [C,mfderiv_id] at D₀
    exact D₀.symm
  exact
    { toLinearEquiv:={A.toLinearMap with invFun:=B,left_inv:=L,right_inv:=R}
      continuous_toFun:=A.continuous
      continuous_invFun:=B.continuous }

theorem original_actual_smooth_homeomorph_derivative_reads_both
    (f:M≃ₜN) (F₀:ContMDiff I J ∞ f) (F₁:ContMDiff J I ∞ f.symm) (x:M) :
    let D:=originalActualSmoothHomeomorphDerivativeEquiv f F₀ F₁ x
    D.toContinuousLinearMap=mfderiv I J f x ∧
      D.symm.toContinuousLinearMap=mfderiv J I f.symm (f x) := ⟨rfl,rfl⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_smooth_homeomorph_derivative_reads_both
