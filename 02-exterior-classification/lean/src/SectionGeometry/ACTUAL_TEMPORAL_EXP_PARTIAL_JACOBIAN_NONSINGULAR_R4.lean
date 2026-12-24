import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_TRUE_CHANGE_OF_VARIABLES_R5
import TOD4_S1_ACTUAL_TEMPORAL_EXP_JACOBIAN_KERNEL_SMOOTH_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The true inverse exponential's partial derivative is nonsingular.
The joint inverse preserves the first coordinate, so a vertical
null column in its second derivative would annihilate the entire
joint column, contrary to the actual inverse identity. -/
theorem actualS1_original_exp_inverse_partial_jacobian_nonsingular
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ w,e w=(w.1,Exp w))
    (z : GeodesicState) (Z : z∈e.target)
    (D : DifferentiableAt ℝ e.symm z) (E' : DifferentiableAt ℝ e (e.symm z)) :
    (actualS1ExpKernelJacobian (actualS1ExpKernelBack e) z).det≠0 := by
  let X := ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let Y := ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  let L := fderiv ℝ e.symm z
  have R : e∘e.symm=ᶠ[𝓝 z] id :=
    (e.open_target.eventually_mem Z).mono (fun w W=>e.right_inv W)
  have DL : (fderiv ℝ e (e.symm z)).comp L=ContinuousLinearMap.id ℝ GeodesicState :=
    (E'.hasFDerivAt.comp z D.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq R)
  have l₀ (w : GeodesicState) (W : L w=0) : w=0 := by
    have H := congrArg (fun f : GeodesicState→L[ℝ]GeodesicState=>f w) DL
    change fderiv ℝ e (e.symm z) (L w)=w at H
    rw [W,map_zero] at H
    exact H.symm
  have A : (fun w=>(e.symm w).1)=ᶠ[𝓝 z] Prod.fst :=
    (e.open_target.eventually_mem Z).mono (fun w W=>by
      have H := (actualS1_exp_kernel_same_inverse_reads_actual_parameter e Exp E w.1 w.2 W).1
      have K := congrArg (fun a : GeodesicState=>a.1) H
      exact K)
  have AX : X.comp L=X :=
    (X.hasFDerivAt.comp z D.hasFDerivAt).unique (X.hasFDerivAt.congr_of_eventuallyEq A)
  have AY : fderiv ℝ (Function.uncurry (actualS1ExpKernelBack e)) z=Y.comp L :=
    (Y.hasFDerivAt.comp z D.hasFDerivAt).fderiv
  let j := actualS1ExpKernelJacobian (actualS1ExpKernelBack e) z
  have k (w : SpaceTimeModel) (W : j w=0) : w=0 := by
    have h := congrArg (fun f : GeodesicState→L[ℝ]SpaceTimeModel=>f (0,w)) AX
    have a : (L (0,w)).1=0 := h
    have b : (L (0,w)).2=0 := by
      change (fderiv ℝ (Function.uncurry (actualS1ExpKernelBack e)) z) (0,w)=0 at W
      rwa [AY] at W
    have K : L (0,w)=0 := Prod.ext a b
    exact congrArg (fun q : GeodesicState=>q.2) (l₀ (0,w) K)
  have ji : Injective j := by
    intro u v H
    exact sub_eq_zero.mp (k _ (by rw [map_sub,H,sub_self]))
  have js : Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=j.toLinearMap) rfl).mp ji
  let J := LinearEquiv.ofBijective j.toLinearMap ⟨ji,js⟩
  exact isUnit_iff_ne_zero.mp J.isUnit_det'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_exp_inverse_partial_jacobian_nonsingular
