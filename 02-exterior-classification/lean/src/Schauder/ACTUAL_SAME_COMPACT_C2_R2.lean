import TOD4_SCHAUDER_ACTUAL_MATCH_HOLDER_HESSIAN_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_HESSIAN_CLASSICAL_R2

/-! Appendix C² output for the same compact graph after the actual
diagram H+B:D²W. The Hölder fixed point may serve as the second
weak derivative because its L² equality was strict. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_same_compact_Schauder_regular_Hessian
    (α S : ℝ) (hα : 0<α) (hα₁ : α<1) (hS : 0<S) :
    ∃ D≥0,∀ (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (_uc : HasCompactSupport u)
    (_ui : Integrable u volume) (_vi : ∀ j,Integrable (v j) volume)
    (_wi : ∀ i j,Integrable (w i j) volume)
    (_u₂ : Integrable (fun x=>u x^2) volume) (_v₂ : ∀ j,Integrable (fun x=>(v j x)^2) volume)
    (_w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (_uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (_vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (H : SpaceModel→ℝ) (B : ActualNewtonMatrixField) (C e C₀ : ℝ),
    0≤C → 0≤e → 0≤C₀ → 18*D*e<1 → 9*e^2<1 →
    tsupport H⊆closedBall (0:SpaceModel) S →
    (∀ x∉closedBall (0:SpaceModel) S,∀ i j,B x i j=0) →
    actualNewtonScalarHolderBound α C H → actualNewtonHolderMatrixBound α e B →
    (∀ x y,|u x-u y|≤C₀*‖x-y‖^α) →
    (∀ j x y,|v j x-v j y|≤C₀*‖x-y‖^α) →
    (∀ᵐ x ∂(volume : Measure SpaceModel),(∑ i : Ix3,w i i x)=
      H x+actualNewtonMatrixContraction B (fun x i j=>w i j x) x) →
    ContDiff ℝ 2 u ∧ (∀ j,graphDir (endUnitAxis j) u=v j) ∧
    actualNewtonHolderMatrixBound α ((D*C)/(1-18*D*e)) (graphCoreHessian u) ∧
    ∀ᵐ x ∂(volume : Measure SpaceModel),∀ i j,graphCoreHessian u x i j=w i j x := by
  obtain ⟨D,hD,get⟩ := actualGraph_same_compact_weak_Hessian_has_Holder_representative α S hα hα₁ hS
  refine ⟨D,hD,?_⟩
  intro u v w uc ui vi wi u₂ v₂ w₂ uv vw H B C e C₀ hC he hC₀ sm sm₂ hs bs HH BH uH vH eq
  obtain ⟨P,PH,ae⟩ := get u v w uc ui vi wi u₂ v₂ w₂ uv vw H B C e hC he sm sm₂ hs bs HH BH eq
  have pi (i j : Ix3) : Integrable (fun x=>P x i j) volume :=
    (wi i j).congr (ae.mono (fun x E=>E i j))
  have Pw (i j : Ix3) : TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (fun x=>P x i j) := by
    intro φ hφ
    have e' : (∫ x,φ x*P x i j)=(∫ x,φ x*w i j x) :=
      integral_congr_ae (ae.mono (fun x E=>by change φ x*P x i j=φ x*w i j x; rw [E i j]))
    exact e'.trans (vw i j φ hφ)
  let N := max C₀ ((D*C)/(1-18*D*e))
  have nn : 0≤N := hC₀.trans (le_max_left _ _)
  have pg (i j : Ix3) (x y : SpaceModel) : |P x i j-P y i j|≤N*‖x-y‖^α :=
    (PH.2 x y i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have ug (x y : SpaceModel) : |u x-u y|≤N*‖x-y‖^α :=
    (uH x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have vg (j : Ix3) (x y : SpaceModel) : |v j x-v j y|≤N*‖x-y‖^α :=
    (vH j x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨c,e',p⟩ := actualGraph_same_weak_Holder_hessian_classical u v (fun i j x=>P x i j)
    ui vi pi uv Pw α N hα nn ug vg pg
  have q : graphCoreHessian u=P := funext (fun x=>funext (fun i=>funext (p x i)))
  exact ⟨c,e',q.symm ▸ PH,ae.mono (fun x E i j=>(p x i j).trans (E i j).symm)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_compact_Schauder_regular_Hessian
