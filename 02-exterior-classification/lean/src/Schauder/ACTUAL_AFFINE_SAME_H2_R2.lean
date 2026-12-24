import TOD4_SCHAUDER_ACTUAL_WEAK_CONST_FRAME_R2

/-! Pull back the original H² graph jets along the actual
normalizing affine diffeomorphism. The quadratic frame
transform is on both weak Hessian slots, with no comma
derivative asserted before the chain rule. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1400000 in
theorem actualGraph_affine_same_H2_weak_jets
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) (Ω : Opens SpaceModel)
    [IsFiniteMeasure ((volume : Measure SpaceModel).restrict Ω)]
    [IsFiniteMeasure ((volume : Measure SpaceModel).restrict ((actualGraphSchauderAffine z E)⁻¹' Ω))]
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω))
    (iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (du : ∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j)) :
    let a := actualGraphSchauderAffine z E
    let O : Opens SpaceModel := ⟨a⁻¹' Ω,Ω.isOpen.preimage a.continuous⟩
    let μ := (volume : Measure SpaceModel).restrict O
    let C := fun (i j : Ix3)=>E (endUnitAxis i) j
    let U := u∘a
    let V := fun j x=>∑ k : Ix3,C j k*v k (a x)
    let W := fun i j x=>∑ k : Ix3,C j k*(∑ l : Ix3,C i l*w l k (a x))
    MemLp U 2 μ ∧ (∀ j,MemLp (V j) 2 μ) ∧ (∀ i j,MemLp (W i j) 2 μ) ∧
    (∀ j,TestedWeakDerivative volume O (endUnitAxis j) U (V j)) ∧
    ∀ i j,TestedWeakDerivative volume O (endUnitAxis i) (V j) (W i j) := by
  intro a O μ C U V W
  have mu : MemLp U 2 μ := actualGraph_affine_restricted_memLp z E Ω Ω.isOpen.measurableSet u 2 iu
  have mv (j : Ix3) : MemLp (v j ∘ a) 2 μ :=
    actualGraph_affine_restricted_memLp z E Ω Ω.isOpen.measurableSet (v j) 2 (iv j)
  have mw (i j : Ix3) : MemLp (w i j ∘ a) 2 μ :=
    actualGraph_affine_restricted_memLp z E Ω Ω.isOpen.measurableSet (w i j) 2 (iw i j)
  let T := fun i j x=>∑ l : Ix3,C i l*w l j (a x)
  have mt (i j : Ix3) : MemLp (T i j) 2 μ :=
    actualGraph_const_row_memLp_two (C i) (fun l=>w l j∘a) (fun l=>mw l j)
  have mV (j : Ix3) : MemLp (V j) 2 μ := actualGraph_const_row_memLp_two (C j) (fun k=>v k∘a) mv
  have mW (i j : Ix3) : MemLp (W i j) 2 μ := actualGraph_const_row_memLp_two (C j) (T i) (mt i)
  have u₁ : LocallyIntegrableOn u Ω volume := (show IntegrableOn u Ω volume from iu.integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have v₁ (j : Ix3) : LocallyIntegrableOn (v j) Ω volume :=
    (show IntegrableOn (v j) Ω volume from (iv j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have w₁ (i j : Ix3) : LocallyIntegrableOn (w i j) Ω volume :=
    (show IntegrableOn (w i j) Ω volume from (iw i j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have v' (j : Ix3) : LocallyIntegrableOn (v j∘a) O volume :=
    (show IntegrableOn (v j∘a) O volume from (mv j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have T' (i j : Ix3) : LocallyIntegrableOn (T i j) O volume :=
    (show IntegrableOn (T i j) O volume from (mt i j).integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  have Vd (j : Ix3) : TestedWeakDerivative volume O (endUnitAxis j) U (V j) :=
    actualGraph_affine_pullback_tested_weak z E Ω u (fun x=>∑ k : Ix3,C j k*v k x) (endUnitAxis j)
      (actualGraph_weak_derivative_along_same_direction Ω u v u₁ v₁ du (E (endUnitAxis j)))
  have Wd (i k : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) (v k∘a) (T i k) :=
    actualGraph_affine_pullback_tested_weak z E Ω (v k) (fun x=>∑ l : Ix3,C i l*w l k x) (endUnitAxis i)
      (actualGraph_weak_derivative_along_same_direction Ω (v k) (fun l=>w l k) (v₁ k) (fun l=>w₁ l k)
        (fun l=>dv l k) (E (endUnitAxis i)))
  have Wr (i j : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) (V j) (W i j) :=
    actualGraph_tested_weak_derivative_const_row O (fun k=>v k∘a) (T i) (C j) (endUnitAxis i) v' (T' i) (Wd i)
  exact ⟨mu,mV,mW,Vd,Wr⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_same_H2_weak_jets
