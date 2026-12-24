import C30RSeatSpin.OriginalPhysicalTheActualUncutOldLimitNeedsOnlyItsOwnHarmonicAnnulusJetsToBuildOneNativeADMMassBookR3
import C30RTod5EveryTruePositiveOldGraphClockReadsExactlyTheSameOriginalStationaryMaximalFluxZero

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The previously obtained old maximal limit, expressed with the
same original product and height, pays the exact adapted normal
divergence in every genuine orbit chart and at every positive clock
scale. In particular the far comparison logarithm may use its actual
small clock; its maximality is not another assumed PDE. -/
theorem c30rTod5_every_true_rechart_and_positive_rescaling_of_the_same_original_old_maximal_limit_pays_its_actual_adapted_normal_divergence
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(e:OpenPartialHomeomorph Q V)(c:ℝ)(cp:0<c):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ u →
    (∀p:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H u p)) →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let E₀:=restMassActualOriginalGraphGlobalProduct N.product u
    let U:=restActualGraphProjection ⁻¹' e.target
    let G:=restMassActualNativeSpacetimeTensorPull
      (fun z=>(restMassActualProductChartRead E₀ e c z).val) H.g
    IsOpen U ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U) ∧
      (∀z,(G z).transpose=G z) ∧ (∀z∈U,(G z).det<0) ∧
      (∀z∈U,0<(restMassPhysicalSpatialBlock G z).det) ∧
      ∀x∈e.target,chartVectorDivergence G (restMassTrueGraphNormal G) (restTimeWrittenSlice 0 x)=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro uc law ec ei E₀ U G
  have spacelike:=c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
    N Qe u uc law
  have pointwise:=c30rTod5_the_actual_old_cofinal_germ_pays_its_own_pointwise_stationary_flux_in_its_original_unit_clock
    N Qe u uc law
  have localSolve(q:Q):∃a:OpenPartialHomeomorph Q V,q∈a.source ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
      sameOldPhysicalPointwiseMaximalFlux N.product u a 1 (a q)=0:=by
    let a:=chartAt SpaceModel q
    exact ⟨a,mem_chart_source SpaceModel q,
      contMDiffOn_chart (I:=CutModel) (n:=∞) (x:=q),
      contMDiffOn_chart_symm (I:=CutModel) (n:=∞) (x:=q),pointwise q⟩
  have same:=the_same_original_old_section_solving_its_actual_flux_in_one_room_at_each_point_solves_it_in_every_genuine_end_chart
    N.product u 1 one_ne_zero uc N.productSmooth N.productInverseSmooth N.flow spacelike localSolve e ec ei
  obtain ⟨Uo,GS,GSym,GDet,GSp,normal⟩:=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence N.product u e c cp.ne'
      uc N.productSmooth N.productInverseSmooth ec ei N.flow spacelike
  refine ⟨Uo,GS,GSym,GDet,GSp,?_⟩
  intro x X
  have h:=the_one_original_stationary_maximal_flux_zero_is_invariant_under_its_genuine_positive_clock_normalization
    N.product u e c cp uc N.productSmooth N.productInverseSmooth ec ei N.flow spacelike x X
  exact (normal x X).mp (h.mpr (same x X))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_true_rechart_and_positive_rescaling_of_the_same_original_old_maximal_limit_pays_its_actual_adapted_normal_divergence
