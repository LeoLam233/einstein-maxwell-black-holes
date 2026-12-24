import _native_ldh_flux_15.C30RSeatFluxMarkedRoom

/-! A restriction of an original spatial chart changes its source and
target, but it does not change its two written functions. The actual
stationary product then reads exactly the same spacetime event for
every written argument. In particular the previously registered
physical box and all four measured rows are retained on its own
centre, without generating another box or differentiating a chart
selection. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_written_chart_restrictions_preserve_the_original_affine_spacetime_room_and_all_registered_physical_rows
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (A B : ActualSpatialMetricAtlas Q)
    (sameMetric : B.metric=A.metric)
    (sameWrite : ∀q,(B.chart q : Q→SpaceModel)=(A.chart q : Q→SpaceModel))
    (sameRead : ∀q,((B.chart q).symm : SpaceModel→Q)=((A.chart q).symm : SpaceModel→Q))
    (θ : ℝ) (q : Q) (S₀ : ActualPairSlot) (K₀ : M3) (Ef X dβ : V3) (β₀ : ℝ) :
    ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ B θ q S₀ K₀ Ef X dβ β₀ ↔
      ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ A θ q S₀ K₀ Ef X dβ β₀ := by
  simp only [ActualRegisteredValuesAndFourRowsInTheSameChamber,restMassActualProductChartRead,
    sameWrite q,sameRead q,sameMetric]

#print axioms the_same_written_chart_restrictions_preserve_the_original_affine_spacetime_room_and_all_registered_physical_rows
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
