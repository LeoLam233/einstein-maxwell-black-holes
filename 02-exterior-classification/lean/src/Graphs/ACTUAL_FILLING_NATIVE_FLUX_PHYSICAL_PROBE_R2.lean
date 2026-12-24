import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_PROBE_PAIRINGS_R3
import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual local flux test becomes one vector in the native
Hilbert gradient space. The chart density and the chart partition
weight occur exactly once, so this same probe pays both the smooth
core calculation and the rough completed solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [Fintype ι]

theorem actualFilling_native_actual_flux_probe_reads_all_same_gradients
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : B) (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart p).target)
    (k : ι) (b φ : SpaceModel→ℝ) (bC : ContinuousOn b O) (b0 : ∀ y∈O,b y≠0)
    (Tφ : SmoothLocalTest O φ)
    (a : Ix3→Ix3→SpaceModel→ℝ) (aC : ∀ i j,ContDiffOn ℝ ∞ (a i j) O) :
    let F := fun i j y=>a i j y*chartDirectional (endUnitAxis j) φ y
    ∃ V : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      ∀ W : Lp (ActualFillingGradientSlots ι) 2 A.volume,
        (∀ i,LocallyIntegrableOn (fun y=>(W ((A.chart p).symm y) (k,i))/b y) O volume)→
        (∫ x,inner ℝ (V x) (W x) ∂A.volume)=
          ∫ y,∑ i : Ix3,∑ j : Ix3,F i j y*(W ((A.chart p).symm y) (k,i)/b y) := by
  classical
  intro F
  have TF (i j : Ix3) : SmoothLocalTest O (F i j) := by
    let ψ := chartDirectional (endUnitAxis j) φ
    have H := actualFilling_written_local_current_compact_cutoff O ψ (fun i=>a i j)
      (Tφ.directional (endUnitAxis j)) (fun i=>aC i j) i
    have Q : ψ*a i j=F i j := by
      funext y
      change ψ y*a i j y=a i j y*ψ y
      exact mul_comm _ _
    exact Q ▸ H
  have E (i j : Ix3) := actualFilling_physical_gradient_probe_reads_ordinary_test A p O Ot b (F i j)
    bC b0 (TF i j).1.continuous (TF i j).2.1 (TF i j).2.2 k i
  choose V H using E
  refine ⟨∑ i : Ix3,∑ j : Ix3,V i j,?_⟩
  intro W L
  rw [←MeasureTheory.L2.inner_def]
  simp_rw [sum_inner,MeasureTheory.L2.inner_def,fun i j=>H i j (W:B→ActualFillingGradientSlots ι)
    (Lp.stronglyMeasurable W).measurable]
  have I (i j : Ix3) : Integrable (fun y=>F i j y*(W ((A.chart p).symm y) (k,i)/b y)) volume :=
    (TF i j).integrable_mul (L i)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ (fun j _=>I i j)).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_actual_flux_probe_reads_all_same_gradients
