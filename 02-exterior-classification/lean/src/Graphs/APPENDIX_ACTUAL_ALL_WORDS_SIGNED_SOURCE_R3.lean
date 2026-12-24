import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FIRST_WORD_LAW
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_REGULARITY_R3

/-! Every finite weak differentiation retains the same original
scalar source, with its sign. The tensors are differentiated in
the actual written chart, using smooth compact tests on that
same open set. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_differentiate_original_weak_all_words
    (Ω : Opens SpaceModel) (I : List Ix3)
    (F : Ix3→SpaceModel→ℝ) (G : SpaceModel→ℝ)
    (f : ∀ i,ContDiffOn ℝ (I.length:WithTop ENat) (F i) Ω)
    (g : ContDiffOn ℝ (I.length:WithTop ENat) G Ω)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i x) G φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphIteratedAxisDerivative I (F i) y)
        (actualGraphIteratedAxisDerivative I G) φ x)=0 := by
  induction I with
  | nil => exact weak
  | cons k I ih =>
    have len : ((k::I).length:WithTop ENat)=(I.length:WithTop ENat)+1 := by simp
    have m : (I.length:WithTop ENat)≤((k::I).length:WithTop ENat) := by
      rw [len]
      exact le_add_of_nonneg_right (by simp)
    have W := ih (fun i=>(f i).of_le m) (g.of_le m)
    have FC (i : Ix3) : ContDiffOn ℝ 1 (actualGraphIteratedAxisDerivative I (F i)) Ω := by
      have C := f i
      rw [len] at C
      exact actualGraph_original_axis_word_regular Ω I (F i) 1 C
    have GC : ContDiffOn ℝ 1 (actualGraphIteratedAxisDerivative I G) Ω := by
      rw [len] at g
      exact actualGraph_original_axis_word_regular Ω I G 1 g
    exact actualGraph_actual_weak_flux_differentiates Ω (fun i=>actualGraphIteratedAxisDerivative I (F i))
      (actualGraphIteratedAxisDerivative I G) FC GC W (endUnitAxis k)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_differentiate_original_weak_all_words
