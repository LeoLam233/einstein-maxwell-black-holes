import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LINEAR_WINDOWS_FINITE_HEIGHT_R4

/-! Isolate a fixed finite original physical Schauder cover,
with the larger source domains and their actual density
bounds. None of these choices depends on a load or solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

structure ActualFillingPreparedPhysicalSchauderCover
    (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) (α : ℝ) where
  N : Finset B
  core : ActualFillingHolderAtlas B N
  chartRead : ∀ i,core.chart i=A.chart i.val
  R : B→ℝ
  Rpos : ∀ x,0<R x
  Rsmall : ∀ x,R x≤1/2
  Rfits : ∀ x,closedBall (A.chart x x) (2*R x)⊆(A.chart x).target
  coreRadius : ∀ i,∃ r>0,r≤R i.val/2 ∧ core.core i=closedBall (A.chart i.val i.val) r
  cost : ℝ
  costPositive : 0<cost
  densityCost : B→ℝ
  densityCostNonneg : ∀ x,0≤densityCost x
  densityBound : ∀ x,ActualGraphLocalScalarHolderBound (closedBall (A.chart x x) (R x)) α (densityCost x)
    (actualHorizontalChartDensity (A.metric x))
  price : ∀ (u : B→ᵇℝ) (f : B→SpaceModel→ℝ) (S E : ℝ),0<S→0≤E→
    Integrable (fun x=>(u x)^2) A.volume→(∫ x,(u x)^2 ∂A.volume)≤E^2→
    (∀ p∈N,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (ball (A.chart p p) (2*R p))) →
    (∀ p∈N,ActualGraphLocalScalarHolderBound (ball (A.chart p p) (R p)) α S (f p)) →
    (∀ p∈N,∀ x∈ball (A.chart p p) (R p),
      actualNewtonMatrixContraction (actualFillingNativeWrittenPrincipal A H w p)
        (graphCoreHessian (u∘(A.chart p).symm)) x=
        actualGraphDriftCorrectedLoad (f p) (actualFillingNativeWrittenDrift A H w p) (u∘(A.chart p).symm) x) →
    ‖u‖≤cost*(S+E) ∧
    ∀ i : N,
      let v := u∘(core.chart i).symm
      ActualGraphLocalScalarHolderBound (core.core i) α (cost*(S+E)) v ∧
      (∀ j,ActualGraphLocalScalarHolderBound (core.core i) α (cost*(S+E)) (graphDir (endUnitAxis j) v)) ∧
      ∀ j k,ActualGraphLocalScalarHolderBound (core.core i) α (cost*(S+E))
        (fun x=>graphCoreHessian v x j k)

set_option maxHeartbeats 2800000 in
theorem actualFilling_construct_prepared_same_physical_Schauder_cover
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sym : ∀ q y,y∈(A.chart q).target→∀ i j,((H.metric q y)⁻¹) i j=((H.metric q y)⁻¹) j i)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i))
    (α : ℝ) (α₀ : 0<α) (α₁ : α<1) :
    Nonempty (ActualFillingPreparedPhysicalSchauderCover A H w α) := by
  classical
  let c := fun q=>actualFillingNativeWrittenPrincipal A H w q
  let b := fun q=>actualFillingNativeWrittenDrift A H w q
  choose r r₀ r₁ rt win d d₀ dρ using
    actualFilling_same_metric_supplies_fixed_buffer_windows_and_density A H HC w W w₀ he sym ell α α₀ α₁
  let U (x : B) : ActualFillingFixedLinearWindow (A.chart x x) (r x) α (c x) (b x) :=
    Classical.choice (win x)
  obtain ⟨N,T,C,C₀,Tr,Tg,price⟩ :=
    actualFilling_finite_fixed_boxes_height_jets_and_ordered_radii A r α c b r₀ rt U
  exact ⟨⟨N,T,Tr,r,r₀,r₁,rt,Tg,C,C₀,d,d₀,dρ,price⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_construct_prepared_same_physical_Schauder_cover
