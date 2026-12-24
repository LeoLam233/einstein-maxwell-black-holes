import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_ACTUAL_GLOBAL_JET_ASCOLI_R4
import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT

/-! Convert the actual scalar and derivative bounds on a single
physical core to the uniform price for all thirteen slots.
No normalization changes a derivative or its Hölder modulus. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

set_option maxHeartbeats 1650000 in
theorem actualFilling_native_Holder_slot_prices_from_true_physical_reads
    (A : ActualFillingHolderAtlas B ι) (α C D : ℝ) (C_D : C≤D) (x₀ : B)
    (u : ActualFillingNormalizedHolderDomain A α x₀) (q : B→ᵇℝ)
    (Z : ∀ i,ActualGraphLocalScalarHolderBound (A.core i) α D (u.val.1∘(A.chart i).symm))
    (J : ∀ i j,ActualGraphLocalScalarHolderBound (A.core i) α C (graphDir (endUnitAxis j) (q∘(A.chart i).symm)))
    (K : ∀ i j k,ActualGraphLocalScalarHolderBound (A.core i) α C
      (fun x=>graphCoreHessian (q∘(A.chart i).symm) x j k))
    (r₁ : ∀ i j (y : A.core i),
      (actualFillingLocalHolderFirst (A.core i) α j (u.val.2 i).val).val.1 y=
        graphDir (endUnitAxis j) (q∘(A.chart i).symm) y.val)
    (r₂ : ∀ i j k (y : A.core i),
      (actualFillingLocalHolderSecond (A.core i) α j k (u.val.2 i).val).val.1 y=
        graphCoreHessian (q∘(A.chart i).symm) y.val k j) :
    (∀ i s x,|(actualFilling_closed_jet_ChIndex α (u.val.2 i) s).val.1 x|≤D) ∧
    ∀ i s x y,|(actualFilling_closed_jet_ChIndex α (u.val.2 i) s).val.1 x-
      (actualFilling_closed_jet_ChIndex α (u.val.2 i) s).val.1 y|≤D*(dist x y)^α := by
  have V (i : ι) (s : ActualFillingHolderJetIndex) :
      ∃ g : SpaceModel→ℝ,ActualGraphLocalScalarHolderBound (A.core i) α D g ∧
        ∀ x : A.core i,(actualFilling_closed_jet_ChIndex α (u.val.2 i) s).val.1 x=g x.val := by
    rcases s with _|j|⟨j,k⟩
    · refine ⟨u.val.1∘(A.chart i).symm,Z i,fun x=>?_⟩
      change (u.val.2 i).val.1.val.1 x=u.val.1 ((A.chart i).symm x.val)
      exact ((actualFilling_holder_domain_same_physical_reads A α x₀ u).2 i x).symm
    · exact ⟨graphDir (endUnitAxis j) (q∘(A.chart i).symm),
        actualGraph_Holder_local_mono_constant _ _ _ _ C_D _ (J i j),r₁ i j⟩
    · exact ⟨(fun y=>graphCoreHessian (q∘(A.chart i).symm) y k j),
        actualGraph_Holder_local_mono_constant _ _ _ _ C_D _ (K i k j),r₂ i j k⟩
  refine ⟨?_,?_⟩
  · intro i s y
    obtain ⟨g,h,r⟩ := V i s
    rw [r]
    exact h.1 y y.property
  · intro i s y t
    obtain ⟨g,h,r⟩ := V i s
    rw [r y,r t]
    change |g y.val-g t.val|≤D*(dist y.val t.val)^α
    rw [dist_eq_norm]
    exact h.2 y y.property t t.property

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Holder_slot_prices_from_true_physical_reads
