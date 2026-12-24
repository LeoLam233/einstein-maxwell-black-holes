import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SOLVER_PREPARED_HOLDER_WINDOW_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COVER_SAME_HOLDER_APPROXIMATION

/-! A notationally small sequence of the very same smooth Hilbert
solutions is retained, instead of expanding the large Hölder norm
carrier through the entire compact proof. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

structure ActualFillingNativeClosedSequence
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (w : B→ℝ) (α : ℝ)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w) (f : B→ᵇℝ) (S C : ℝ) where
  F : ℕ→B→ℝ
  uniformLoad : TendstoUniformly F f atTop
  mem : ∀ n,MemLp (F n) 2 A.volume
  boundedLoad : ∀ n x,|F n x|≤S
  boundedF : ∀ x,|f x|≤S
  u : ℕ→B→ᵇℝ
  zeroMean : ∀ n,(∫ x,u n x ∂A.volume)=0
  sameInverse : ∀ n,(u n:B→ℝ)=ᵐ[A.volume] ((K.inverse ((mem n).toLp (F n))):B→ℝ)
  boundedHeight : ∀ n,‖u n‖≤C
  C2 : ∀ n i,ContDiffOn ℝ 2 (u n∘(J.core.chart i).symm) (J.core.chart i).target
  holderHeight : ∀ n i,ActualGraphLocalScalarHolderBound (J.core.core i) α C (u n∘(J.core.chart i).symm)
  holderGradient : ∀ n i j,ActualGraphLocalScalarHolderBound (J.core.core i) α C
    (graphDir (endUnitAxis j) (u n∘(J.core.chart i).symm))
  holderHessian : ∀ n i j k,ActualGraphLocalScalarHolderBound (J.core.core i) α C
    (fun y=>graphCoreHessian (u n∘(J.core.chart i).symm) y j k)
  sameEquation : ∀ n i y,y∈interior (J.core.core i)→
    let v := u n∘(J.core.chart i).symm
    actualNewtonMatrixContraction (actualFillingNativeWrittenPrincipal A H w i.val)
      (graphCoreHessian v) y=
      actualGraphDriftCorrectedLoad (fun t=>actualHorizontalChartDensity (A.metric i.val) t*
        F n ((J.core.chart i).symm t)) (actualFillingNativeWrittenDrift A H w i.val) v y

set_option maxHeartbeats 1900000 in
theorem actualFilling_build_same_inverse_sequence_for_fixed_approximation
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (w : B→ℝ) (α : ℝ)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P L : ℝ) (P₀ : 0<P) (L₀ : 0≤L)
    (f : B→ᵇℝ) (fB : ∀ x,|f x|≤L)
    (F : ℕ→B→ℝ) (F₀ : ∀ n,F n∈actualFillingSmoothMeanZeroCore A.volume)
    (FL : TendstoUniformly F f atTop) (FB : ∀ n x,|F n x|≤P)
    (FW : ∀ n (i : J.N),ActualGraphLocalScalarHolderBound
      (closedBall (A.chart i.val i.val) (J.R i.val)) α P
      (fun y=>actualHorizontalChartDensity (A.metric i.val) y*F n ((A.chart i.val).symm y))) :
    Nonempty (ActualFillingNativeClosedSequence A H w α J K f (P+L) (J.cost*(P+K.price*P))) := by
  let FM (n : ℕ) : MemLp (F n) 2 A.volume := MemLp.of_bound
    (F₀ n).1.continuous.measurable.aestronglyMeasurable P
      (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using FB n x))
  choose u u₀ uV ub uC uH uJ uK uEq using fun n=>
    actualFilling_one_same_native_smooth_solution_gets_prepared_Holder_price
      A H w α J K he (F n) (F₀ n) (FM n) P P₀ (FB n) (FW n)
  exact ⟨⟨F,FL,FM,fun n x=>(FB n x).trans (le_add_of_nonneg_right L₀),
    fun x=>(fB x).trans (le_add_of_nonneg_left P₀.le),u,u₀,uV,ub,uC,uH,uJ,uK,uEq⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_build_same_inverse_sequence_for_fixed_approximation