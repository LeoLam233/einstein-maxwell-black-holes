import TOD4_SCHAUDER_ACTUAL_SAME_COMPACT_C2_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_L2_JETS_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_SAME_EQUATION_R3

/-! A normalized original graph chart now feeds the genuine
Schauder fixed point. The original weak Hessian is the only
Hessian on either side of the physical cutoff identity. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_weak_cut_slots_zero_off_support
    (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (x : SpaceModel) (hx : x∉tsupport η) :
    (∀ i j,actualGraphWeakCutHessian η u v w i j x=0) ∧
      η x=0 ∧
      (∀ i,chartDirectional (endUnitAxis i) η x=0) ∧
      ∀ i j,chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x=0 := by
  have a : η x=0 := image_eq_zero_of_notMem_tsupport hx
  have b (i : Ix3) : chartDirectional (endUnitAxis i) η x=0 := by
    rw [chartDirectional,fderiv_of_notMem_tsupport ℝ hx]
    rfl
  have c (i j : Ix3) :
      chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x=0 := by
    have s : tsupport (chartDirectional (endUnitAxis j) η)⊆tsupport η := by
      apply closure_minimal _ (isClosed_tsupport η)
      intro y hy
      by_contra hy'
      exact hy (by rw [chartDirectional,fderiv_of_notMem_tsupport ℝ hy']; rfl)
    rw [chartDirectional,fderiv_of_notMem_tsupport ℝ (fun h=>hx (s h))]
    rfl
  exact ⟨fun i j=>by simp only [actualGraphWeakCutHessian,a,b,c,zero_mul,add_zero],
    a,b,c⟩

set_option maxHeartbeats 1800000 in
theorem actualGraph_same_normalized_local_Schauder
    (α S : ℝ) (hα : 0<α) (hα₁ : α<1) (hS : 0<S) :
    ∃ D≥0,∀ (Ω : Opens SpaceModel) [IsFiniteMeasure ((volume : Measure SpaceModel).restrict Ω)]
    (η χ u source : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (_hη : SmoothLocalTest Ω η)
    (_s : ∀ x∈tsupport η,χ x=1)
    (_sym : ∀ x∈Ω,∀ i j,A x i j=A x j i)
    (_iu : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω))
    (_iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (_iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (_du : ∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j))
    (_dv : ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j))
    (_eq : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Ω,
      actualNewtonMatrixContraction A (fun x i j=>w i j x) x=source x)
    (C e C₀ : ℝ), 0≤C → 0≤e → 0≤C₀ → 18*D*e<1 → 9*e^2<1 →
    let H := actualGraphCutSchauderH η u source v A
    let B := actualGraphCutSchauderB χ A
    let W := actualGraphWeakCutValue η u
    let V := actualGraphWeakCutGradient η u v
    tsupport H⊆closedBall (0:SpaceModel) S →
    (∀ x∉closedBall (0:SpaceModel) S,∀ i j,B x i j=0) →
    actualNewtonScalarHolderBound α C H → actualNewtonHolderMatrixBound α e B →
    (∀ x y,|W x-W y|≤C₀*‖x-y‖^α) →
    (∀ j x y,|V j x-V j y|≤C₀*‖x-y‖^α) →
    ContDiff ℝ 2 W ∧
    actualNewtonHolderMatrixBound α ((D*C)/(1-18*D*e)) (graphCoreHessian W) := by
  obtain ⟨D,hD,regular⟩ := actualGraph_same_compact_Schauder_regular_Hessian α S hα hα₁ hS
  refine ⟨D,hD,?_⟩
  intro Ω _ η χ u source v w A hη s sym iu iv iw du dv eq C e C₀ hC he hC₀ h₀ h₁ H B W V sh sb hp hpr w₀ v₀
  have uI : LocallyIntegrableOn u Ω volume :=
    (show IntegrableOn u Ω volume from iu.integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have vI (j : Ix3) : LocallyIntegrableOn (v j) Ω volume :=
    (show IntegrableOn (v j) Ω volume from (iv j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have wI (i j : Ix3) : LocallyIntegrableOn (w i j) Ω volume :=
    (show IntegrableOn (w i j) Ω volume from (iw i j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  obtain ⟨iW,iV,iQ⟩ := actualGraph_exact_cutoff_weak_jets Ω η u v w hη uI vI wI du dv
  obtain ⟨mW,mV,mQ⟩ := actualGraph_cutoff_value_gradient_Hessian_all_L2 Ω η u v w hη iu iv iw
  have Is (a : SpaceModel→ℝ) (q : MemLp a 2 volume) : Integrable (fun x=>(a x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable).1 q
  let Q := actualGraphWeakCutHessian η u v w
  have E : ∀ᵐ x ∂(volume : Measure SpaceModel),(∑ i : Ix3,Q i i x)=
      H x+actualNewtonMatrixContraction B (fun x i j=>Q i j x) x := by
    have G := (ae_restrict_iff' Ω.isOpen.measurableSet).mp eq
    filter_upwards [G] with x gx
    by_cases hx : x∈Ω
    · have ph : χ x=1 ∨ ∀ i j,actualGraphWeakCutHessian η u v w i j x=0 := by
        by_cases hy : x∈tsupport η
        · exact Or.inl (s x hy)
        · exact Or.inr (actualGraph_weak_cut_slots_zero_off_support η u v w x hy).1
      exact actualGraph_actual_cutoff_Schauder_equation η χ u source v w A x (sym x hx) (gx hx) ph
    · obtain ⟨q₀,a,b,c⟩ := actualGraph_weak_cut_slots_zero_off_support η u v w x (fun p=>hx (hη.2.2 p))
      simp only [Q,q₀,H,actualGraphCutSchauderH,a,b,c,actualNewtonMatrixContraction,
        mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have G := regular W V Q hη.2.1.mul_right iW (fun j=>(iV j).1) (fun i j=>(iQ i j).1)
    (Is W mW) (fun j=>Is (V j) (mV j)) (fun i j=>Is (Q i j) (mQ i j))
    (fun j=>(iV j).2) (fun i j=>(iQ i j).2) H B C e C₀ hC he hC₀ h₀ h₁ sh sb hp hpr w₀ v₀ E
  exact ⟨G.1,G.2.2.1⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_weak_cut_slots_zero_off_support
#print axioms EMClassification.Tod4.actualGraph_same_normalized_local_Schauder
