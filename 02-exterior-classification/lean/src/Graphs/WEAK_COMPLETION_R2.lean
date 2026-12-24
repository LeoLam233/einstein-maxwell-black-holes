import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Module.Basic

/-! The true closed graph-space construction for the variational
maximal equation. A core consists of genuine scalar/gradient
pairs on one physical density. Its closure is Hilbert; weak tests
and the mean-zero constraint pass to the very same completion. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

variable {L G : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

abbrev StationaryGraphHilbertPair (L G : Type*) := WithLp 2 (L×G)

def stationaryGraphScalarRead :
    StationaryGraphHilbertPair L G →L[ℝ] L :=
  (ContinuousLinearMap.fst ℝ L G).comp (WithLp.prodContinuousLinearEquiv 2 ℝ L G).toContinuousLinearMap

def stationaryGraphGradientRead :
    StationaryGraphHilbertPair L G →L[ℝ] G :=
  (ContinuousLinearMap.snd ℝ L G).comp (WithLp.prodContinuousLinearEquiv 2 ℝ L G).toContinuousLinearMap

abbrev StationaryGraphCompleted (D : Submodule ℝ (StationaryGraphHilbertPair L G)) :=
  D.topologicalClosure

instance stationaryGraph_completed_complete [CompleteSpace L] [CompleteSpace G]
    (D : Submodule ℝ (StationaryGraphHilbertPair L G)) :
    CompleteSpace (StationaryGraphCompleted D) :=
  D.isClosed_topologicalClosure.completeSpace_coe

def stationaryGraphCompleteScalar (D : Submodule ℝ (StationaryGraphHilbertPair L G)) :
    StationaryGraphCompleted D →L[ℝ] L :=
  stationaryGraphScalarRead.comp D.topologicalClosure.subtypeL

def stationaryGraphCompleteGradient (D : Submodule ℝ (StationaryGraphHilbertPair L G)) :
    StationaryGraphCompleted D →L[ℝ] G :=
  stationaryGraphGradientRead.comp D.topologicalClosure.subtypeL

theorem stationaryGraph_complete_norm
    (D : Submodule ℝ (StationaryGraphHilbertPair L G)) (u : StationaryGraphCompleted D) :
    ‖u‖^2=‖stationaryGraphCompleteScalar D u‖^2+‖stationaryGraphCompleteGradient D u‖^2 := by
  change ‖(u : StationaryGraphHilbertPair L G)‖^2 =
    ‖(WithLp.ofLp (u : StationaryGraphHilbertPair L G)).1‖^2 +
    ‖(WithLp.ofLp (u : StationaryGraphHilbertPair L G)).2‖^2
  exact WithLp.prod_norm_sq_eq_of_L2 (u : StationaryGraphHilbertPair L G)

theorem stationaryGraphComplete_actual_graph_closed
    (D : Submodule ℝ (StationaryGraphHilbertPair L G)) :
    IsClosed (range (fun u : StationaryGraphCompleted D =>
      (stationaryGraphCompleteScalar D u,stationaryGraphCompleteGradient D u))) := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ L G
  have hRange :
      range (fun u : StationaryGraphCompleted D =>
        (stationaryGraphCompleteScalar D u,stationaryGraphCompleteGradient D u)) =
        A '' (D.topologicalClosure : Set (StationaryGraphHilbertPair L G)) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  rw [hRange]
  exact A.toHomeomorph.isClosedMap _ D.isClosed_topologicalClosure

def stationaryGraphWeakTest (φ : L) (ψ : G) : StationaryGraphHilbertPair L G →L[ℝ] ℝ :=
  ((innerSL ℝ φ).comp stationaryGraphScalarRead) +
    ((innerSL ℝ ψ).comp stationaryGraphGradientRead)

theorem stationaryGraph_weakTest_closed
    (D : Submodule ℝ (StationaryGraphHilbertPair L G)) (T : StationaryGraphHilbertPair L G →L[ℝ] ℝ)
    (hT : ∀ u ∈ D,T u=0) (u : StationaryGraphCompleted D) : T u=0 := by
  have hK : IsClosed {v | T v=0} := isClosed_eq T.continuous continuous_const
  exact closure_minimal hT hK u.property

theorem stationaryGraphWeakTest_apply (φ : L) (ψ : G) (u : StationaryGraphHilbertPair L G) :
    stationaryGraphWeakTest φ ψ u =
      inner ℝ φ (stationaryGraphScalarRead u) + inner ℝ ψ (stationaryGraphGradientRead u) := by
  rfl

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X)

abbrev StationaryGraphSpaceScalar := Lp ℝ 2 μ
abbrev StationaryGraphSpaceGradient (F : Type*) [NormedAddCommGroup F] := Lp F 2 μ

theorem actualStationaryGraphWeakIntegrals_pass_to_completion
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : Submodule ℝ (StationaryGraphHilbertPair (StationaryGraphSpaceScalar μ)
      (StationaryGraphSpaceGradient μ F)))
    (φ : StationaryGraphSpaceScalar μ) (ψ : StationaryGraphSpaceGradient μ F)
    (hCore : ∀ u ∈ D,
      (∫ y, inner ℝ (φ y) (stationaryGraphScalarRead u y) ∂μ) +
      (∫ y, inner ℝ (ψ y) (stationaryGraphGradientRead u y) ∂μ) = 0)
    (u : StationaryGraphCompleted D) :
    (∫ y, inner ℝ (φ y) (stationaryGraphCompleteScalar D u y) ∂μ) +
    (∫ y, inner ℝ (ψ y) (stationaryGraphCompleteGradient D u y) ∂μ) = 0 := by
  have h (w : StationaryGraphHilbertPair (StationaryGraphSpaceScalar μ)
      (StationaryGraphSpaceGradient μ F)) (hw : w ∈ D) :
      stationaryGraphWeakTest φ ψ w=0 := by
    rw [stationaryGraphWeakTest_apply,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    exact hCore w hw
  have hz := stationaryGraph_weakTest_closed D (stationaryGraphWeakTest φ ψ) h u
  rw [stationaryGraphWeakTest_apply,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at hz
  exact hz

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraph_complete_norm
#print axioms EMClassification.Tod4.stationaryGraphComplete_actual_graph_closed
#print axioms EMClassification.Tod4.stationaryGraph_weakTest_closed
#print axioms EMClassification.Tod4.actualStationaryGraphWeakIntegrals_pass_to_completion