import TOD4_SCHAUDER_ACTUAL_PHYSICAL_RADIUS_HESSIAN_PRICE_R2
import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT

/-! For the genuine smooth graph of one physical chart the
normalized radius-three estimates, exact transformed PDE, and
normalized Hölder source all use the one original affine map. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1250000 in
theorem actualGraph_center_original_smooth_normalized_data
    (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (O : Opens SpaceModel) (z : SpaceModel) (r α U H S ML : ℝ)
    (r₀ : 0<r) (hα : 0≤α) (H₀ : 0≤H) (S₀ : 0≤S) (ML₀ : 0≤ML)
    (L : SpaceModel→L[ℝ]SpaceModel) (P : Matrix Ix3 Ix3 ℝ)
    (pk : (show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i)*P.transpose=1)
    (pL : ∀ i j,|L (endUnitAxis j) i|≤ML) :
    let a := fun x=>z+r • L x
    let B := actualGraphNormalizedCoefficient A P L z r
    let g := fun x=>r^2*f (a x)
    let d := r*‖L‖
    MapsTo a (ball (0:SpaceModel) 3) O →
    ContDiffOn ℝ 2 u O →
    (∀ x∈O,|u x|≤U) →
    (∀ x∈O,∀ i j,|graphCoreHessian u x i j|≤H) →
    ActualGraphLocalScalarHolderBound O α S f →
    (∀ x∈O,∀ i j,A x i j=A x j i) →
    (∀ x∈O,actualNewtonMatrixContraction A (graphCoreHessian u) x=f x) →
    ContDiffOn ℝ 2 (u∘a) (ball (0:SpaceModel) 3) ∧
    (∀ x∈ball (0:SpaceModel) 3,|(u∘a) x|≤U) ∧
    (∀ x∈ball (0:SpaceModel) 3,∀ i j,|graphCoreHessian (u∘a) x i j|≤9*ML^2*r^2*H) ∧
    ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 2) α (r^2*(S*(1+d^α))) g ∧
    (∀ x∈ball (0:SpaceModel) 2,∀ i j,B x i j=B x j i) ∧
    ∀ x∈ball (0:SpaceModel) 2,actualNewtonMatrixContraction B (graphCoreHessian (u∘a)) x=g x := by
  intro a B g d fit uc uh wb sf sym equation
  let M : Matrix Ix3 Ix3 ℝ := fun i j=>L (endUnitAxis j) i
  have ac : ContDiff ℝ 2 a := by
    change ContDiff ℝ 2 (fun x=>z+(r • L) x)
    exact contDiff_const.add (r • L).contDiff
  have s₂ : ball (0:SpaceModel) 2⊆ball (0:SpaceModel) 3 := ball_subset_ball (by norm_num)
  have am : MapsTo a (ball (0:SpaceModel) 2) O := fun _ hx=>fit (s₂ hx)
  have ds : 0≤d := mul_nonneg r₀.le (norm_nonneg _)
  have Lprice (x y : SpaceModel) : ‖a x-a y‖≤d*‖x-y‖ := by
    unfold a d
    rw [add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos r₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L _) r₀.le
  have sf' := actualGraph_Holder_local_scalar_along_affine O (ball (0:SpaceModel) 2) a f S d α S₀ ds hα am Lprice sf
  have sG := actualGraph_Holder_local_scalar_scaled (ball (0:SpaceModel) 2) α (S*(1+d^α)) (r^2) (f∘a)
    sf'
  have sb : ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 2) α (r^2*(S*(1+d^α))) g := by
    simpa only [g,Function.comp_apply,abs_of_nonneg (sq_nonneg r)] using sG
  have H' (x : SpaceModel) (hx : x∈ball (0:SpaceModel) 3) :
      (show Matrix Ix3 Ix3 ℝ from graphCoreHessian (u∘a) x)=
        r^2 • (M.transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*M) :=
    actualGraph_classical_hessian_physical_scale u O uc z L x r (fit hx)
  have HW (x : SpaceModel) (hx : x∈ball (0:SpaceModel) 3) (i j : Ix3) :
      |graphCoreHessian (u∘a) x i j|≤9*ML^2*r^2*H := by
    have w := actualGraph_normalized_spatial_congruence_price (graphCoreHessian u (a x)) M H ML
      H₀ ML₀ (wb _ (fit hx)) pL i j
    have e := congrArg (fun A₀ : Matrix Ix3 Ix3 ℝ=>A₀ i j) (H' x hx)
    change _ = r^2*(M.transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*M) i j at e
    rw [e,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left w (sq_nonneg r)).trans_eq (by ring)
  have Bs (x : SpaceModel) (hx : x∈ball (0:SpaceModel) 2) (i j : Ix3) : B x i j=B x j i := by
    have symm : (A (a x)).transpose=A (a x) :=
      Matrix.ext (fun i j=>sym _ (am hx) j i)
    have q : (B x).transpose=B x := by
      change (P.transpose*A (a x)*P).transpose=P.transpose*A (a x)*P
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,symm,Matrix.mul_assoc]
    exact congrArg (fun Q : Matrix Ix3 Ix3 ℝ=>Q j i) q
  refine ⟨uc.comp ac.contDiffOn fit,fun x hx=>uh _ (fit hx),HW,sb,Bs,?_⟩
  intro x hx
  change actualGraphMatrixPair (P.transpose*A (a x)*P) (graphCoreHessian (u∘a) x)=r^2*f (a x)
  calc
    _ = actualGraphMatrixPair (P.transpose*A (a x)*P)
        (r^2 • (M.transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*M)) :=
      congrArg (actualGraphMatrixPair (P.transpose*A (a x)*P)) (H' x (s₂ hx))
    _ = r^2*actualGraphMatrixPair (A (a x)) (graphCoreHessian u (a x)) :=
      actualGraph_same_affine_principal_Hessian_contraction _ _ M P.transpose pk r
    _ = _ := by rw [show actualGraphMatrixPair (A (a x)) (graphCoreHessian u (a x))=f (a x) from equation _ (am hx)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_center_original_smooth_normalized_data
