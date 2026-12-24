import TOD4_SCHAUDER_ACTUAL_WEAK_HESSIAN_COMPARISON_R3
import TOD4_SCHAUDER_ACTUAL_NEWTON_FIXED_POINT_FROM_SOURCE_R2
import TOD4_SCHAUDER_ACTUAL_MATRIX_L2_UNIQUENESS_R2

/-! The same compact graph Hessian has the canonical Hölder
representative. Its identity with the weak slots is obtained in
the actual L² norm by the manuscript contraction; the pointwise
Hölder fixed point does not change the original solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1600000 in
theorem actualGraph_same_compact_weak_Hessian_has_Holder_representative
    (α S : ℝ) (hα : 0<α) (hα₁ : α<1) (hS : 0<S) :
    ∃ D≥0,∀ (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (_uc : HasCompactSupport u)
    (_ui : Integrable u volume) (_vi : ∀ j,Integrable (v j) volume)
    (_wi : ∀ i j,Integrable (w i j) volume)
    (_u₂ : Integrable (fun x=>u x^2) volume) (_v₂ : ∀ j,Integrable (fun x=>(v j x)^2) volume)
    (_w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (_uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (_vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (H : SpaceModel→ℝ) (B : ActualNewtonMatrixField) (C e : ℝ),
    0≤C → 0≤e → 18*D*e<1 → 9*e^2<1 →
    tsupport H⊆closedBall (0:SpaceModel) S →
    (∀ x∉closedBall (0:SpaceModel) S,∀ i j,B x i j=0) →
    actualNewtonScalarHolderBound α C H → actualNewtonHolderMatrixBound α e B →
    (∀ᵐ x ∂(volume : Measure SpaceModel),(∑ i : Ix3,w i i x)=
      H x+actualNewtonMatrixContraction B (fun x i j=>w i j x) x) →
    ∃ P : ActualNewtonMatrixField,
      actualNewtonHolderMatrixBound α ((D*C)/(1-18*D*e)) P ∧
      ∀ᵐ x ∂(volume : Measure SpaceModel),∀ i j,w i j x=P x i j := by
  obtain ⟨D,hD,fix⟩ := actualNewton_true_Holder_schauder_fixed_point S α hα hα₁
  refine ⟨D,hD,?_⟩
  intro u v w uc ui vi wi u₂ v₂ w₂ uv vw H B C e hC he sm sm₂ hs bs HH BH eq
  obtain ⟨P,fixP,PH⟩ := fix H B C e hC he hs bs HH BH sm
  let U := fun x i j=>w i j x
  let W := H+actualNewtonMatrixContraction B P
  have C₀ : 0≤(D*C)/(1-18*D*e) := div_nonneg (mul_nonneg hD hC) (by linarith only [sm])
  let Ce := (D*C)/(1-18*D*e)
  have WH : actualNewtonScalarHolderBound α (C+18*e*Ce) W := by
    obtain ⟨h₀,h₁⟩ := actualNewton_matrix_contraction_Holder_prices B P α e Ce he C₀ BH PH
    exact actualNewton_scalar_Holder_add H (actualNewtonMatrixContraction B P) α C (18*e*Ce) HH
      ⟨fun x=>(h₀ x).trans (by nlinarith only [mul_nonneg he C₀]),h₁⟩
  have WS : tsupport W⊆closedBall (0:SpaceModel) S :=
    actualNewton_scalar_support_add H (actualNewtonMatrixContraction B P) _ isClosed_closedBall hs
      (actualNewton_matrix_contraction_keeps_support B P _ isClosed_closedBall bs)
  have F : actualNewtonCompensatedHessian W=P := fixP
  obtain ⟨L,E⟩ := actualGraph_actual_weak_Hessian_canonical_Newton_comparison
    u v w uc ui vi wi u₂ v₂ w₂ uv vw W α (C+18*e*Ce) S hα hα₁ (by positivity) hS WH WS
  rw [F] at L E
  have m (i j : Ix3) : AEStronglyMeasurable (fun x=>(U-P) x i j) volume :=
    (wi i j).aestronglyMeasurable.sub (L i j).aestronglyMeasurable
  have cp (i j : Ix3) : Continuous (fun x=>B x i j) :=
    actualNewton_scalarHolder_continuous _ α e hα (fun x y=>BH.2 x y i j)
  have hm : AEStronglyMeasurable (fun x=>(actualNewtonMatrixContraction B (U-P) x)^2)
      (volume : Measure SpaceModel) := by
    apply AEStronglyMeasurable.pow
    unfold actualNewtonMatrixContraction
    have T (i j : Ix3) : AEStronglyMeasurable (fun x=>B x i j*(U-P) x i j) (volume : Measure SpaceModel) :=
      (cp i j).aestronglyMeasurable.mul (m i j)
    have I (i : Ix3) : AEStronglyMeasurable (fun x=>∑ j : Ix3,B x i j*(U-P) x i j) (volume : Measure SpaceModel) := by
      simp only [Fin.sum_univ_three]
      exact ((T i 0).add (T i 1)).add (T i 2)
    let S := fun i x=>∑ j : Ix3,B x i j*(U-P) x i j
    have K : AEStronglyMeasurable (S 0+S 1+S 2) (volume : Measure SpaceModel) :=
      ((I 0).add (I 1)).add (I 2)
    have E₀ : (fun x=>∑ i : Ix3,∑ j : Ix3,B x i j*(U-P) x i j)=S 0+S 1+S 2 := by
      funext x
      change (∑ i : Ix3,S i x)=S 0 x+S 1 x+S 2 x
      exact Fin.sum_univ_three _
    rw [E₀]
    exact K
  have hp : Integrable (actualNewtonMatrixSquared (U-P)) volume := by
    unfold actualNewtonMatrixSquared
    refine integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>?_))
    have J := (actualGraph_memLp_two_of_integrable_square (w i j) (wi i j).aestronglyMeasurable
      (w₂ i j)).sub (L i j)
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm (m i j)).1 J
  have E' : (∫ x,actualNewtonMatrixSquared (U-P) x)=
      ∫ x,(actualNewtonMatrixContraction B (U-P) x)^2 := by
    change (∫ x,∑ i : Ix3,∑ j : Ix3,(w i j x-P x i j)^2)=_
    rw [E]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx,actualNewton_matrix_contraction_sub B U P]
    change (H x+actualNewtonMatrixContraction B U x-
      (H x+actualNewtonMatrixContraction B P x))^2=
      (actualNewtonMatrixContraction B U x-actualNewtonMatrixContraction B P x)^2
    ring
  exact ⟨P,PH,actualNewton_matrix_L2_fixed_point_unique B U P e he sm₂
    (Eventually.of_forall BH.1) hp hm E'⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_compact_weak_Hessian_has_Holder_representative
