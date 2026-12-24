import C30RSeatSpin.OriginalPhysicalTheActualLocalOverlappingFiniteGraphRoomsConstructOnePhysicalDoubledAtlasAndItsOriginalReflection
import Mathlib.Analysis.Convex.Contractible

/-! The finite-face atlas already registered on the real double
has simply connected sources in the same positive/copy charts
and the chosen genuine local convex crossing charts. No round
or single whole-component crossing chart is used. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem actual_spin_original_chart_source_connected_transfers_through_identical_whole_targets
    {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    (a : OpenPartialHomeomorph X SpaceModel) (b : OpenPartialHomeomorph Q SpaceModel)
    (same : a.target=b.target) (sc : SimplyConnectedSpace b.source) : SimplyConnectedSpace a.source := by
  letI : SimplyConnectedSpace b.source := sc
  let E : a.source≃ₜ b.source := a.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr same).trans b.toHomeomorphSourceTarget.symm)
  exact E.toHomotopyEquiv.simplyConnectedSpace

theorem the_same_actual_finite_double_has_its_simply_connected_chart_sources_from_its_unchanged_positive_atlas_and_only_local_convex_crossing_targets
    {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas X) (U : Set X) (uo : IsOpen U) [Nonempty U]
    (e : U≃ₜ Q) (P : ActualSpatialMetricAtlas Q) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (K : I→ActualSpinMetricDoubleRoom X)
    (positive : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U uo e P p)
    (copied : ∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U uo e P p))
    (original : ∀p : Q,SimplyConnectedSpace (P.chart p).source)
    (cross : ∀x,x∉U→ρ x∉U→∃ i,x∈(K i).chart.source ∧ A.chart x=(K i).chart)
    (conv : ∀i,Convex ℝ (K i).chart.target) :
    ∀ x,SimplyConnectedSpace (A.chart x).source := by
  intro x
  by_cases xu : x∈U
  · let p : U := ⟨x,xu⟩
    have target : (A.chart x).target=(P.chart (e p)).target := by
      change (A.chart p.val).target=_
      rw [positive p,actual_spin_the_original_positive_chart_keeps_its_whole_written_target]
    exact actual_spin_original_chart_source_connected_transfers_through_identical_whole_targets
      (A.chart x) (P.chart (e p)) target (original _)
  · by_cases xr : ρ x∈U
    · let p : U := ⟨ρ x,xr⟩
      have rx : ρ p.val=x := inv x
      have target : (A.chart x).target=(P.chart (e p)).target := by
        rw [←rx,copied p,OpenPartialHomeomorph.trans_target]
        have eq : (actualSpinOriginalChartInThePositiveHalf U uo e P p).target=(P.chart (e p)).target :=
          actual_spin_the_original_positive_chart_keeps_its_whole_written_target U uo e P p
        simpa only [Homeomorph.toOpenPartialHomeomorph_target,preimage_univ,inter_univ] using eq
      exact actual_spin_original_chart_source_connected_transfers_through_identical_whole_targets
        (A.chart x) (P.chart (e p)) target (original _)
    · obtain ⟨i,ix,ch⟩ := cross x xu xr
      rw [ch]
      letI : ContractibleSpace (K i).chart.target :=
        (conv i).contractibleSpace ⟨(K i).chart x,(K i).chart.map_source ix⟩
      exact (K i).chart.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace

#print axioms the_same_actual_finite_double_has_its_simply_connected_chart_sources_from_its_unchanged_positive_atlas_and_only_local_convex_crossing_targets
end
end EMClassification.Tod3.SpinEnd
