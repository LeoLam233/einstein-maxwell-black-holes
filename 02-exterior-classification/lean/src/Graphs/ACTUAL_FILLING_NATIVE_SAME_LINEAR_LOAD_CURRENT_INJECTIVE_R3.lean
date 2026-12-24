import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_INJECTIVE_FROM_ZERO_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_POINT_NORMALIZED_KERNEL_ZERO

/-! The linear equation is read in the same finite atlas and
the same physical density as the actual graph residual. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]
variable [Fintype ι]

variable [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B]

set_option maxHeartbeats 1900000 in
theorem actualFilling_native_linear_operator_injective_from_same_C2_physical_current
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (ell : ∀ p y,y∈(A.chart p).target→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i))
    (T : ActualFillingHolderAtlas B ι)
    (K : ∀ i,∃ z : SpaceModel,∃ r>0,T.core i=closedBall z r)
    (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (mean : (B→ᵇℝ)→L[ℝ]ℝ)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]ActualFillingNormalizedHolderRange T α mean)
    (Q : ∀ u : ActualFillingNormalizedHolderDomain T α x₀,ContMDiff CutModel 𝓘(ℝ) 2 (u.val.1:B→ℝ))
    (R : ∀ u : ActualFillingNormalizedHolderDomain T α x₀,
      ((L u).val.1:B→ℝ)= (actualFillingNativeC2LinearCurrent A H HC he TC w u.val.1 W (Q u)).samePhysicalDiv) :
    Injective L := by
  apply actualFilling_native_Holder_linear_injective_from_zero_height T K α α₀ x₀ L
  intro u U
  let J := actualFillingNativeC2LinearCurrent A H HC he TC w (u.val.1:B→ℝ) W (Q u)
  have N : (L u).val.1=(0:B→ᵇℝ) := congrArg (fun a : ActualFillingNormalizedHolderRange T α mean=>a.val.1) U
  have S : ((L u).val.1:B→ℝ)=0 := congrArg (fun a : B→ᵇℝ=>(a:B→ℝ)) N
  have div : J.samePhysicalDiv=0 := (R u).symm.trans S
  exact actualFilling_same_physical_current_zero_point_normalized_height A H HC he TC w (u.val.1:B→ℝ) W (Q u)
    w₀ ell div x₀ (actualFilling_holder_domain_same_physical_reads T α x₀ u).1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_linear_operator_injective_from_same_C2_physical_current
