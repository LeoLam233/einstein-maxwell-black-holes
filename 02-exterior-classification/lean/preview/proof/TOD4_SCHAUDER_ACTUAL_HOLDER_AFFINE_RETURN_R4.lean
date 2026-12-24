import TOD4_SCHAUDER_ACTUAL_CLASSICAL_HESSIAN_AFFINE_R5
import TOD4_SCHAUDER_ACTUAL_SPATIAL_NORMALIZATION_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! Move the Holder Hessian price on the real normalized
space back to the original affine germ. The two inverse
frame factors and the physical Hölder scale are explicit. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_classical_Hessian_germ_congr
    (u v : SpaceModel→ℝ) (x : SpaceModel) (eq : u=ᶠ[𝓝 x] v) (i j : Ix3) :
    graphCoreHessian u x i j=graphCoreHessian v x i j := by
  have h : graphDir (endUnitAxis j) u=ᶠ[𝓝 x] graphDir (endUnitAxis j) v := by
    filter_upwards [eq.eventuallyEq_nhds] with y hy
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis j)) hy.fderiv_eq
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) h.fderiv_eq

set_option maxHeartbeats 1050000 in
theorem actualGraph_Holder_classical_Hessian_return_same
    (U : Set SpaceModel) (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (u W : SpaceModel→ℝ) (WC : ContDiff ℝ 2 W) (α C M : ℝ)
    (α₀ : 0≤α) (C₀ : 0≤C) (M₀ : 0≤M)
    (H : actualNewtonHolderMatrixBound α C (graphCoreHessian W))
    (P : ∀ i j,|(E.symm (endUnitAxis j)) i|≤M)
    (germ : ∀ x∈U,W=ᶠ[𝓝 (E.symm (x-z))]
      u ∘ actualGraphSchauderAffine z E) :
    let D := 9*M^2*C*(1+‖E.symm.toContinuousLinearMap‖^α)
    (∀ x∈U,ContDiffAt ℝ 2 u x) ∧
    ∀ i j,ActualGraphLocalScalarHolderBound U α D (fun x=>graphCoreHessian u x i j) := by
  intro D
  let b := fun x=>E.symm (x-z)
  let a := actualGraphSchauderAffine z E
  let HW : SpaceModel→Matrix Ix3 Ix3 ℝ := fun x i j=>graphCoreHessian W x i j
  let Q : Matrix Ix3 Ix3 ℝ := fun i j=>E.symm (endUnitAxis j) i
  have G (x : SpaceModel) (hx : x∈U) : W∘b=ᶠ[𝓝 x] u := by
    have t : ContinuousAt b x :=
      E.symm.continuous.continuousAt.comp ((continuous_id.sub continuous_const).continuousAt)
    have t' : Tendsto b (𝓝 x) (𝓝 (b x)) := t.tendsto
    have hbb (y : SpaceModel) : a (b y)=y := by
      change z+E (E.symm (y-z))=y
      rw [E.apply_symm_apply]
      abel
    filter_upwards [t'.eventually (germ x hx)] with y hy
    exact hy.trans (congrArg u (hbb y))
  have p (x : SpaceModel) : b x=E.symm (-z)+E.symm x := by
    unfold b
    rw [sub_eq_add_neg,map_add,map_neg,add_comm]
  have p' : b=(fun x=>E.symm (-z)+E.symm.toContinuousLinearMap x) := funext p
  have A (x : SpaceModel) (hx : x∈U) (i j : Ix3) :
      graphCoreHessian u x i j=(Q.transpose*HW (b x)*Q) i j := by
    have t := actualGraph_classical_composed_affine_Hessian W WC
      (E.symm (-z)) E.symm.toContinuousLinearMap x i j
    have q : graphCoreHessian (W∘b) x i j=(Q.transpose*HW (b x)*Q) i j := by
      rw [p']
      exact t
    exact (actualGraph_classical_Hessian_germ_congr _ _ x (G x hx) i j).symm.trans q
  have w : ContDiff ℝ 2 (W∘b) := WC.comp (E.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have d₀ : 0≤‖E.symm.toContinuousLinearMap‖^α := Real.rpow_nonneg (norm_nonneg _) _
  have l (x y : SpaceModel) : ‖b x-b y‖≤‖E.symm.toContinuousLinearMap‖*‖x-y‖ := by
    unfold b
    rw [←map_sub,sub_sub_sub_cancel_right]
    exact ContinuousLinearMap.le_opNorm E.symm.toContinuousLinearMap (x-y)
  refine ⟨fun x hx=>w.contDiffAt.congr_of_eventuallyEq (G x hx).symm,fun i j=>⟨?_,?_⟩⟩
  · intro x hx
    have B := actualGraph_normalized_spatial_congruence_price _ Q C M C₀ M₀ (H.1 (b x)) P i j
    change |graphCoreHessian u x i j|≤D
    rw [A x hx]
    exact B.trans (by
      dsimp only [D]
      nlinarith only [mul_nonneg (show 0≤9*M^2*C by positivity) d₀])
  · intro x hx y hy
    change |graphCoreHessian u x i j-graphCoreHessian u y i j|≤D*‖x-y‖^α
    rw [A x hx,A y hy]
    have eq : Q.transpose*HW (b x)*Q-Q.transpose*HW (b y)*Q=
        Q.transpose*(HW (b x)-HW (b y))*Q := by noncomm_ring
    rw [show _-_=(Q.transpose*(HW (b x)-HW (b y))*Q) i j from
      congrArg (fun X : Matrix Ix3 Ix3 ℝ=>X i j) eq]
    have B := actualGraph_normalized_spatial_congruence_price _ Q (C*‖b x-b y‖^α) M
      (mul_nonneg C₀ (Real.rpow_nonneg (norm_nonneg _) _)) M₀ (H.2 (b x) (b y)) P i j
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (l x y) α₀) C₀
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
    refine B.trans ((mul_le_mul_of_nonneg_left h (show 0≤9*M^2 by positivity)).trans ?_)
    dsimp only [D]
    have K := mul_nonneg (show 0≤9*M^2*C by positivity) (Real.rpow_nonneg (norm_nonneg (x-y)) α)
    nlinarith only [K]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_classical_Hessian_germ_congr
#print axioms EMClassification.Tod4.actualGraph_Holder_classical_Hessian_return_same