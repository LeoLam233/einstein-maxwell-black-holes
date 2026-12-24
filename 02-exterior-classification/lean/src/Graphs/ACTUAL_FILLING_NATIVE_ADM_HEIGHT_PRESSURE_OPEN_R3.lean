import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_HOLDER_PRESSURE_OPEN
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_HOLDER_PRESSURE_CLOSED_CORE_R2

/-! On each physical compact core the full Hölder pressure
continuous map has a positive uniform margin. Finite-chart
covariance promotes positivity to every written chart. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

def ActualFillingNativeADMAtlas.pressureAdmissible
    {A : ActualSpatialMetricAtlas B} (D : ActualFillingNativeADMAtlas A) (s : ℝ) (u : B→ℝ) : Prop :=
  ∀ p y,y∈(A.chart p).target→0<stationaryGraphPressure (D.metricAt s p)
    (actualFillingNativeGraphSlope A u p) (actualFillingNativeADMRead p y)

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 2750000 in
theorem actualFilling_own_ADM_pressure_is_open_on_actual_Holder_pair
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (q : ι→B) (Tq : ∀ i,T.chart i=A.chart (q i))
    (dense : ∀ i,T.core i⊆closure (interior (T.core i)))
    (compact : ∀ i,IsCompact (T.core i : Set SpaceModel))
    (nonempty : ∀ i,(T.core i : Set SpaceModel).Nonempty)
    (C : ∀ i,ActualFillingHolderCoefficientJets (T.core i) α)
    (R : ∀ i,ActualFillingHolderADMAtomsRead (T.core i) α (D.metric (q i)) (D.shift (q i)) (C i))
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (Z : D.pressureAdmissible z.1 z.2.val.1) :
    ∀ᶠ v in 𝓝 z,D.pressureAdmissible v.1 v.2.val.1 := by
  let P := fun i (v : ℝ×ActualFillingNormalizedHolderDomain T α x₀)=>
    (actualFillingPhysicalPressurePoly (X:=T.core i) α).eval α
      (fun j=>actualFillingHolderSamePhysicalAtoms T α x₀ i (C i) j v)
  have pe (v : ℝ×ActualFillingNormalizedHolderDomain T α x₀) (i : ι) (x : T.core i) :
      (P i v).val.1 x=stationaryGraphPressure (D.metricAt v.1 (q i))
        (actualFillingNativeGraphSlope A v.2.val.1 (q i)) (actualFillingNativeADMRead (q i) x.val) :=
    actualFilling_own_Holder_pressure_equals_same_physical_closed_core A D T α α₀ x₀ hq he
      i (q i) (Tq i) (dense i) (C i) (R i) v x
  have Ep (i : ι) : ∀ᶠ v in 𝓝 z,∀ x : T.core i,0<(P i v).val.1 x := by
    let _ : CompactSpace (T.core i) := isCompact_iff_compactSpace.mp (compact i)
    obtain ⟨Y,Yin⟩ := nonempty i
    let _ : Nonempty (T.core i) := ⟨⟨Y,Yin⟩⟩
    have p0 (x : T.core i) : 0<(P i z).val.1 x := by
      have X := T.core_in_target i x.property
      rw [Tq i] at X
      rw [pe]
      exact Z (q i) x.val X
    let a : ActualFillingPhysicalJetAtom→(ℝ×ActualFillingNormalizedHolderDomain T α x₀)→
        actualGraphHolderSubmodule (T.core i) α :=
      actualFillingHolderSamePhysicalAtoms T α x₀ i (C i)
    have J (k : ActualFillingPhysicalJetAtom) : ActualFillingHasStrictHolderDerivative α z (a k) :=
      actualFilling_Holder_atoms_of_same_filling_are_strict_after_physical_writing T α x₀ i (C i) z k
    have K : ActualFillingHasStrictHolderDerivative α z (P i) :=
      actualFillingPhysicalPressurePoly_strict_for_same_Holder_atoms (X:=T.core i)
        (E:=ℝ×ActualFillingNormalizedHolderDomain T α x₀) α a z J
    obtain ⟨_,K⟩ := K
    exact actualFilling_same_compact_Holder_positive_open_of_continuous α (P i) z K.continuousAt p0
  have E : ∀ᶠ v in 𝓝 z,∀ i,∀ x : T.core i,0<(P i v).val.1 x := Filter.eventually_all.mpr Ep
  filter_upwards [E] with v V
  have vv : ContMDiff CutModel 𝓘(ℝ) 2 (v.2.val.1:B→ℝ) :=
    actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ v.2
  have U (p : B) := actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) (v.2.val.1:B→ℝ) vv
  have read (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
    unfold actualFillingNativeADMRead
    rw [ContinuousLinearEquiv.apply_symm_apply]
  apply actualFilling_global_pressure_positive_from_same_finite_cover A T q Tq (D.metricAt v.1)
    actualFillingNativeADMRead (actualFillingNativeGraphSlope A v.2.val.1)
    (fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric D v.1 p y Y).1)
    (fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric D v.1 p y Y).2)
    (D.same_metric_overlap v.1)
    (actualFilling_native_graph_slope_same_C2_chart_covector A v.2.val.1 actualFillingNativeADMRead read U)
  intro i x X
  exact (pe v i ⟨x,interior_subset X⟩) ▸ V i ⟨x,interior_subset X⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_own_ADM_pressure_is_open_on_actual_Holder_pair
