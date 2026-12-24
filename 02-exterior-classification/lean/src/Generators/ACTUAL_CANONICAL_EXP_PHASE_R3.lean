import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_CHART_INDEPENDENT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A single exponential on the original physical phase space. Outside
the geodesic existence domain its default value is never used. -/
def actualExpPhase (x : M × SpaceTimeModel) : M × SpaceTimeModel := by
  classical
  exact if h : ∃ y, H.Flight 1 x y then Classical.choose h else x

def actualExpBase (x : M × SpaceTimeModel) : M := (H.actualExpPhase x).1

theorem actualExpPhase_eq_of_true_flight {x y : M × SpaceTimeModel}
    (h : H.Flight 1 x y) : H.actualExpPhase x = y := by
  classical
  let hex : ∃ v, H.Flight 1 x v := ⟨y,h⟩
  unfold actualExpPhase
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).right h

theorem actualExpBase_eq_written_launch (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    {u : GeodesicState} (hu : u ∈ A.domain) :
    H.actualExpBase (phaseOut p u) = (extChartAt STModel p).symm (A.exp u) := by
  have he := congrArg Prod.fst
    (H.actualExpPhase_eq_of_true_flight (H.actualChartIVP_unitFlight p A hp hu))
  change H.actualExpBase (phaseOut p u) =
    (extChartAt STModel p).symm (A.unitArc u 1).1 at he
  rwa [A.unitArc_one hu] at he

theorem actualExpBase_written_launch_germ
    {X : Type*} [TopologicalSpace X] {x : X} (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    (u : X → GeodesicState) (h : ∀ᶠ y in 𝓝 x, u y ∈ A.domain) :
    (H.actualExpBase ∘ phaseOut p ∘ u) =ᶠ[𝓝 x]
      (extChartAt STModel p).symm ∘ A.exp ∘ u := by
  filter_upwards [h] with y hy
  exact H.actualExpBase_eq_written_launch p A hp hy

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualExpPhase_eq_of_true_flight
#print axioms EMClassification.ClassificationInput.actualExpBase_eq_written_launch
#print axioms EMClassification.ClassificationInput.actualExpBase_written_launch_germ