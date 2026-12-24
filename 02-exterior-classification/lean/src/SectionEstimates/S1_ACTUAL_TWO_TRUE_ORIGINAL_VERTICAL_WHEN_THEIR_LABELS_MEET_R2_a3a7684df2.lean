import TOD4_TOD5_S1_ACTUAL_ORIGINAL_NORMALIZED_VERTICAL_ARC_DERIVATIVE_READS_IN_EITHER_TRUE_SAME_SOURCE_INVERSE_CHART
import TOD4_TOD5_S1_ACTUAL_TRUE_VERTICAL_MOTIONS_ON_THE_SEPARATED_THICKENING_PASTE_BY_SAME_INVERSE_ROOM_ODE_GERMS

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1NativeTemporalVelocity (τ : X→ℝ) (V : (y : M)→TVec y)
    (A : OpenPartialHomeomorph X M) (p : M) (z : SpaceTimeModel) : SpaceTimeModel :=
  (fderiv ℝ (τ∘A.symm∘(extChartAt STModel p).symm) z (writtenTime V p z))⁻¹•writtenTime V p z

structure ActualS1PhysicalTemporalNativeRoom (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y) where
  A : OpenPartialHomeomorph X M
  p : M
  U : Set X
  openU : IsOpen U
  inA : U⊆A.source
  physical : EqOn π A A.source
  inChart : MapsTo π U (extChartAt STModel p).source
  temporalD : ∀ x∈U,DifferentiableAt ℝ (τ∘A.symm∘(extChartAt STModel p).symm) (extChartAt STModel p (π x))
  velS : ∀ x∈U,ContDiffAt ℝ 1 (actualS1NativeTemporalVelocity τ V A p) (extChartAt STModel p (π x))

namespace ActualS1PhysicalTemporalNativeRoom
variable {π : X→M} {τ : X→ℝ} {V : (y : M)→TVec y}

def nativeChart (R : ActualS1PhysicalTemporalNativeRoom π τ V) : OpenPartialHomeomorph X SpaceTimeModel :=
  R.A.trans (actualS1PhysicalOpenExtendedChart R.p)

omit [IsManifold STModel ∞ M] in
theorem mem_nativeChart (R : ActualS1PhysicalTemporalNativeRoom π τ V) {x : X} (X : x∈R.U) :
    x∈R.nativeChart.source := by
  refine ⟨R.inA X,?_⟩
  change R.A x∈(extChartAt STModel R.p).source
  rw [←R.physical (R.inA X)]
  exact R.inChart X

omit [IsManifold STModel ∞ M] in
theorem nativeChart_read (R : ActualS1PhysicalTemporalNativeRoom π τ V) {x : X} (X : x∈R.U) :
    R.nativeChart x=(extChartAt STModel R.p) (π x) := by
  change extChartAt STModel R.p (R.A x)=_
  rw [R.physical (R.inA X)]

def readsArc (R : ActualS1PhysicalTemporalNativeRoom π τ V) (c : ℝ→X) (t : ℝ) : Prop :=
  c t∈R.U ∧ HasDerivAt ((extChartAt STModel R.p)∘π∘c)
    (actualS1NativeTemporalVelocity τ V R.A R.p ((extChartAt STModel R.p) (π (c t)))) t

omit [IsManifold STModel ∞ M] in
theorem germ_in_own_chart (R : ActualS1PhysicalTemporalNativeRoom π τ V) (c : ℝ→X) (t : ℝ)
    (N : ∀ᶠ u in 𝓝 t,R.readsArc c u) :
    ∀ᶠ u in 𝓝 t,c u∈R.nativeChart.source ∧ HasDerivAt (R.nativeChart∘c)
      (actualS1NativeTemporalVelocity τ V R.A R.p (R.nativeChart (c u))) u := by
  have Ev : (R.nativeChart∘c)=ᶠ[𝓝 t] (extChartAt STModel R.p)∘π∘c :=
    N.mono (fun u U=>R.nativeChart_read U.1)
  filter_upwards [N,eventually_eventually_nhds.mpr Ev] with u U E
  refine ⟨R.mem_nativeChart U.1,?_⟩
  rw [R.nativeChart_read U.1]
  exact U.2.congr_of_eventuallyEq E

end ActualS1PhysicalTemporalNativeRoom

set_option maxHeartbeats 1800000 in
/-- A meeting of two actual labelled vertical curves, even at
different native clock parameters, gives one true original
source inverse room in which both solve exactly the same smooth
normalized ordinary equation. The physical projections alone
are never used to identify endpoints. -/
theorem ClassificationInput.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (y : M)→TVec y)
    (A B : ActualS1PhysicalTemporalNativeRoom π τ V)
    (I J : Set ℝ) (Io : IsOpen I) (Jo : IsOpen J)
    (c d : ℝ→X) (dC : ContinuousOn d J)
    (cP : ∀ u∈I,A.readsArc c u) (dP : ∀ u∈J,B.readsArc d u)
    (t s : ℝ) (T : t∈I) (U : s∈J) (E : c t=d s) :
    ∃ e : OpenPartialHomeomorph X SpaceTimeModel,∃ Z : SpaceTimeModel→SpaceTimeModel,
      c t∈e.source∧ContDiffAt ℝ 1 Z (e (c t)) ∧
      (∀ᶠ u in 𝓝 t,c u∈e.source∧HasDerivAt (e∘c) (Z (e (c u))) u) ∧
      (∀ᶠ u in 𝓝 s,d u∈e.source∧HasDerivAt (e∘d) (Z (e (d u))) u) := by
  let Z := actualS1NativeTemporalVelocity τ V A.A A.p
  have A0 := (cP t T).1
  have D0 : d s∈A.U := E ▸ A0
  have near : ∀ᶠ u in 𝓝 s,d u∈A.U :=
    ((dC s U).continuousAt (Jo.mem_nhds U)).tendsto.eventually (A.openU.eventually_mem D0)
  have repl : ∀ᶠ u in 𝓝 s,A.readsArc d u := by
    filter_upwards [Jo.eventually_mem U,near] with u U' X'
    have d' := dP u U'
    refine ⟨X',?_⟩
    exact H.actualS1_normalized_vertical_arc_derivative_is_native_chart_independent_at_same_source
      π πC τ V B.A A.A B.physical A.physical B.p A.p d u ((dC u U').continuousAt (Jo.mem_nhds U'))
      ⟨B.inA d'.1,A.inA X'⟩ (B.inChart d'.1) (A.inChart X') (A.temporalD _ X') d'.2
  exact ⟨A.nativeChart,Z,A.mem_nativeChart A0,
    by rw [A.nativeChart_read A0]; exact A.velS _ A0,
    A.germ_in_own_chart c t ((Io.eventually_mem T).mono cP),A.germ_in_own_chart d s repl⟩

end
end EMClassification
#print axioms EMClassification.ActualS1PhysicalTemporalNativeRoom.germ_in_own_chart
#print axioms EMClassification.ClassificationInput.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source

