import C30RTod5TheActualTwoCoreCopiesAndMeasuredEndBandsAssembleOneGenuinePositiveFillingPathBookAndItsOwnOldSeedR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory TopologicalSpace
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B I:Type*}[TopologicalSpace B][T2Space B]{d:B→ℝ}
local notation "X" => (ActualFillingDouble d)

/-- Recover the continuation atlas and finite physical volume on the very
same installed compact double and chosen native chart at each point.
These are the structures already used in its old seed proof, without
choosing a different atlas or reference measure for continuation. -/
theorem c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)
    (xc:CompactSpace X)(xt:T2Space X)(xs:SecondCountableTopology X)(xn:ConnectedSpace X)(p₀:X):
    letI:ChartedSpace SpaceModel X:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
    letI:CompactSpace X:=xc
    letI:T2Space X:=xt
    letI:SecondCountableTopology X:=xs
    letI:ConnectedSpace X:=xn
    letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    letI:MeasurableSpace X:=borel X
    letI:BorelSpace X:=⟨rfl⟩
    letI:Nonempty X:=⟨p₀⟩
    ∀(A:ActualSpatialMetricAtlas X)(j:X→I),
      (∀x,A.chart x=C.chart (j x))→
      (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)∧
      (∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)∧
      IsFiniteMeasure A.volume:=by
  letI:ChartedSpace SpaceModel X:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
  letI:CompactSpace X:=xc
  letI:T2Space X:=xt
  letI:SecondCountableTopology X:=xs
  letI:ConnectedSpace X:=xn
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨p₀⟩
  intro A j cj
  letI:IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  letI:IsFiniteMeasure A.volume:=⟨isCompact_univ.measure_lt_top⟩
  have chart(p:X):A.chart p∈IsManifold.maximalAtlas CutModel ∞ X:=by
    rw [cj p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
  exact ⟨fun p=>contMDiffOn_symm_of_mem_maximalAtlas (chart p),
    fun p=>contMDiffOn_of_mem_maximalAtlas (chart p),inferInstance⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
