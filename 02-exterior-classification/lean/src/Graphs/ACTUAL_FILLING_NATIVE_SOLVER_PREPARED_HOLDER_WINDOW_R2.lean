import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_PHYSICAL_SCHAUDER_COVER
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_PHYSICAL_SOLVER_PACK

/-! One smooth load and its same genuine Hilbert solution
pass into the fixed prepared Hölder windows. The written
coefficient, exact drift, and normalization are unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B]

set_option maxHeartbeats 2450000 in
theorem actualFilling_one_same_native_smooth_solution_gets_prepared_Holder_price
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (w : B→ℝ) (α : ℝ) (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (F : B→ℝ) (F₀ : F∈actualFillingSmoothMeanZeroCore A.volume) (FM : MemLp F 2 A.volume)
    (P : ℝ) (P₀ : 0<P) (FB : ∀ x,|F x|≤P)
    (FW : ∀ i : J.N,ActualGraphLocalScalarHolderBound (closedBall (A.chart i.val i.val) (J.R i.val)) α P
      (fun y=>actualHorizontalChartDensity (A.metric i.val) y*F ((A.chart i.val).symm y))) :
    let C := J.cost*(P+K.price*P)
    ∃ u : B→ᵇℝ,
      (∫ x,u x ∂A.volume)=0 ∧ (u:B→ℝ)=ᵐ[A.volume] ((K.inverse (FM.toLp F)):B→ℝ) ∧
      ‖u‖≤C ∧
      (∀ i,ContDiffOn ℝ 2 (u∘(J.core.chart i).symm) (J.core.chart i).target) ∧
      (∀ i,ActualGraphLocalScalarHolderBound (J.core.core i) α C (u∘(J.core.chart i).symm)) ∧
      (∀ i j,ActualGraphLocalScalarHolderBound (J.core.core i) α C (graphDir (endUnitAxis j) (u∘(J.core.chart i).symm))) ∧
      (∀ i j k,ActualGraphLocalScalarHolderBound (J.core.core i) α C
        (fun y=>graphCoreHessian (u∘(J.core.chart i).symm) y j k)) ∧
      ∀ i y,y∈interior (J.core.core i)→
        let v := u∘(J.core.chart i).symm
        actualNewtonMatrixContraction (actualFillingNativeWrittenPrincipal A H w i.val) (graphCoreHessian v) y=
          actualGraphDriftCorrectedLoad (fun z=>actualHorizontalChartDensity (A.metric i.val) z*
            F ((J.core.chart i).symm z)) (actualFillingNativeWrittenDrift A H w i.val) v y := by
  intro C
  let E := K.price*P
  have E₀ : 0≤E := mul_nonneg K.priceNonneg P₀.le
  obtain ⟨u,uS,uR,u₀,uI,uE,uEq⟩ := K.lift F F₀.1 F₀.2 FM P P₀.le FB
  let f := fun q z=>actualHorizontalChartDensity (A.metric q) z*F ((A.chart q).symm z)
  have uC (q : B) : ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target :=
    (actualFilling_written_scalar_smooth_on_same_chart (A.chart q) (he q) (u:B→ℝ) uS).of_le (by simp)
  have small (q : B) : ball (A.chart q q) (J.R q)⊆(A.chart q).target :=
    ((ball_subset_ball (by linarith only [J.Rpos q])).trans ball_subset_closedBall).trans (J.Rfits q)
  have wr (q : B) (Q : q∈J.N) :
      ActualGraphLocalScalarHolderBound (ball (A.chart q q) (J.R q)) α P (f q) :=
    actualGraph_local_Holder_mono_domain _ _ ball_subset_closedBall α P (f q) (FW ⟨q,Q⟩)
  have price := J.price u f P E P₀ E₀ uI uE
    (fun q _=>(uC q).mono (ball_subset_closedBall.trans (J.Rfits q))) wr
    (fun q _ y Y=>uEq q y (small q Y))
  refine ⟨u,u₀,uR,price.1,?_,fun i=>(price.2 i).1,fun i=>(price.2 i).2.1,fun i=>(price.2 i).2.2,?_⟩
  · intro i
    rw [J.chartRead i]
    exact uC i.val
  · intro i y Y
    rw [J.chartRead i]
    have yT : y∈(A.chart i.val).target := by
      rw [←J.chartRead i]
      exact J.core.core_in_target i (interior_subset Y)
    exact uEq i.val y yT

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_one_same_native_smooth_solution_gets_prepared_Holder_price
