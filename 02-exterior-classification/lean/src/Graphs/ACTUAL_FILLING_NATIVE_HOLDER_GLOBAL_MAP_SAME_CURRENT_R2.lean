import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_RESIDUAL_SAME_CONTINUOUS_FIELD_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_PACK_PHYSICAL_CHART_RESIDUAL_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_DERIVATIVE_SAME_RANGE_CLOSED_R2
import Mathlib.Topology.Sequences

/-! The true C¹-current divergence determines all chart values
of the mean-zero nonlinear operator. The derivative glues in
the same range by closedness, with no further compatibility or
extra mean-subtraction assumption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_continuous_Holder_core_reads_dense_interior
    (S : Set SpaceModel) (α : ℝ) (SS : S⊆closure (interior S))
    (F : actualGraphHolderSubmodule S α)
    (f : SpaceModel→ℝ) (C : ContinuousOn f S)
    (O : ∀ x : S,x.val∈interior S→F.val.1 x=f x.val) :
    ∀ x : S,F.val.1 x=f x.val := by
  let F' := fun x : S=>f x.val
  have C' : Continuous F' := continuousOn_iff_continuous_domRestrict.mp C
  intro x
  obtain ⟨a,ab,A⟩ := mem_closure_iff_seq_limit.mp (SS x.property)
  let q : ℕ→S := fun n=>⟨a n,interior_subset (ab n)⟩
  have Q : Tendsto q atTop (𝓝 x) := tendsto_subtype_rng.mpr A
  have d := (F.val.1.continuous.continuousAt (x:=x)).tendsto.comp Q
  have f' := (C'.continuousAt (x:=x)).tendsto.comp Q
  have E : (F.val.1∘q)=(F'∘q) := funext (fun n=>O (q n) (ab n))
  rw [E] at d
  exact tendsto_nhds_unique d f'

variable {B ι E : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B] [Nonempty B] [IsManifold CutModel ∞ B]
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2500000 in
theorem actualFilling_same_global_nonlinear_Holder_map_from_written_rows
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (hA : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ)
    (dense : ∀ i,T.core i⊆closure (interior (T.core i)))
    (r : E→ActualFillingC2RegisteredGraphData A) (z : E)
    (R : ∀ i,E→actualGraphHolderSubmodule (T.core i) α)
    (D : ∀ i,E→L[ℝ]actualGraphHolderSubmodule (T.core i) α)
    (H : ∀ i,HasStrictFDerivAt (R i) (D i) z)
    (C : ∀ᶠ v in 𝓝 z,∀ i (y : T.core i),y.val∈interior (T.core i) →
      (R i v).val.1 y=(r v).residual ((T.chart i).symm y.val)) :
    let m := actualFillingHolderSamePhysicalMean A.volume
    ∃ F : E→ActualFillingNormalizedHolderRange T α m,
      (∃ L,HasStrictFDerivAt F L z ∧
        ∀ i,((ContinuousLinearMap.proj i).comp
          ((actualFillingNativeHolderRangeChartSlots T α m).comp L))=D i) ∧
      ∀ᶠ v in 𝓝 z,(F v).val.1=(r v).residual ∧ (F v).val.2=fun i=>R i v := by
  classical
  intro m
  let Good := fun v=>∀ i (y : T.core i),(R i v).val.1 y=(r v).residual ((T.chart i).symm y.val)
  have eGood : ∀ᶠ v in 𝓝 z,Good v := by
    filter_upwards [C] with v V
    intro i
    refine actualFilling_continuous_Holder_core_reads_dense_interior (T.core i) α (dense i)
      (R i v) (fun y=>(r v).residual ((T.chart i).symm y)) ?_ (V i)
    · exact (r v).residual_continuous_same_physical_field.comp_continuousOn
        ((T.chart i).symm.continuousOn.mono (T.core_in_target i))
  have X (v : E) (V : Good v) :
      ∃ F : ActualFillingNormalizedHolderRange T α m,
        (F.val.1:B→ℝ)=(r v).residual ∧ F.val.2=fun i=>R i v :=
    actualFilling_native_range_from_same_compatible_Holder_chart_residual T α A.volume (r v).residual
      ((r v).residual_same_fixed_volume_mean_zero hA).2 (fun i=>R i v) V
  let F : E→ActualFillingNormalizedHolderRange T α m := fun v=>
    if V : Good v then Classical.choose (X v V) else 0
  have J : ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(r v).residual∧(F v).val.2=fun i=>R i v := by
    filter_upwards [eGood] with v V
    simp only [F,dite_eq_left V]
    exact Classical.choose_spec (X v V)
  have K (i : ι) : HasStrictFDerivAt (fun v=>(F v).val.2 i) (D i) z :=
    (H i).congr_of_eventuallyEq (J.mono (fun _ V=>(congrFun V.2 i).symm))
  exact ⟨F,actualFilling_native_mu_zero_chart_derivatives_glue_automatically T α m F z D K,J⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_continuous_Holder_core_reads_dense_interior
#print axioms EMClassification.Tod4.actualFilling_same_global_nonlinear_Holder_map_from_written_rows
