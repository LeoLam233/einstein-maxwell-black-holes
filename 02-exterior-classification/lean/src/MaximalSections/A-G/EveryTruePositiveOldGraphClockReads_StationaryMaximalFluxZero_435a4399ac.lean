import C30RTod5EachActualPositiveAffineClockChangePreservesDivergenceOfItsSameUncutOldAdaptedNormal
import C30RSeatSpin.OriginalPhysicalTheSameOldMaximalSectionKeepsItsActualStationaryFluxEquationInEveryGenuineSpatialRechartR3

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)}

/-- Both sides use the same old maximal graph. In the adapted product
the transition rescales its free time coordinate and fixes the very
same zero slice. The genuine future unit normal and its divergence
are transported, so its flux zero is the one in the ADM clock. -/
theorem the_one_original_stationary_maximal_flux_zero_is_invariant_under_its_genuine_positive_clock_normalization
    (W : ℝ×Y ≃ H.actualOutsideOpen) (u : Y → ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (cp : 0 < c)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (flow : ∀ t q, (W (t,q)).val = H.flow.eval t (W (0,q)).val)
    (sp : let σ := fun q => (W (u q,q)).val
      ∀ q (a : TangentSpace CutModel q), a ≠ 0 →
        0 < H.g (σ q) (mfderiv CutModel STModel σ q a) (mfderiv CutModel STModel σ q a))
    (x : SpaceModel) (hx : x ∈ e.target) :
    sameOldPhysicalPointwiseMaximalFlux W u e c x = 0 ↔
      sameOldPhysicalPointwiseMaximalFlux W u e 1 x = 0 := by
  let E := restMassActualOriginalGraphGlobalProduct W u
  let P := restActualGraphProjection
  let T := restTimeWrittenSlice 0
  let U := P ⁻¹' e.target
  let s := fun z => (restMassActualProductChartRead E e c z).val
  let s' := fun z => (restMassActualProductChartRead E e 1 z).val
  let G := restMassActualNativeSpacetimeTensorPull s H.g
  let G' := restMassActualNativeSpacetimeTensorPull s' H.g
  let J : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
    ((c • axisRead 0).smulRight (eAxis 0)) + restSpatialToSpaceTime.comp P
  have Jread (z : SpaceTimeModel) : J z = restTimeWrittenSlice (c*z 0) (P z) := rfl
  have clock (z : SpaceTimeModel) : J z 0 = c*z 0 :=
    (rest_time_written_slice_reads (c*z 0) (P z) (0:Ix3)).1
  have PJ (z : SpaceTimeModel) : P (J z) = P z :=
    rest_actual_graph_projection_slice (c*z 0) (P z)
  have maps : MapsTo J U U := by
    intro z hz
    change P (J z) ∈ e.target
    exact (PJ z).symm ▸ hz
  have Jfix : J (T x) = T x := by
    rw [Jread]
    unfold T
    rw [(rest_time_written_slice_reads 0 x (0:Ix3)).1, mul_zero]
    exact congrArg (restTimeWrittenSlice 0) (rest_actual_graph_projection_slice 0 x)
  have xU : T x ∈ U := by
    change P (restTimeWrittenSlice 0 x) ∈ e.target
    exact (rest_actual_graph_projection_slice 0 x).symm ▸ hx
  have read : s = s' ∘ J := by
    funext z
    change (E (c*z 0,e.symm (P z))).val = (E (1*J z 0,e.symm (P (J z)))).val
    rw [one_mul, clock, PJ]
  obtain ⟨Uo,GC,GS,GD,GP,gr⟩ :=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
      W u e c cp.ne' uC WC WI eC eI flow sp
  obtain ⟨_,HC,HS,HD,HP,hr⟩ :=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
      W u e 1 one_ne_zero uC WC WI eC eI flow sp
  have EC := (rest_mass_actual_original_graph_global_product_smooth_both_ways W u uC WC WI).1
  have sC₀ : ContMDiffOn NativeSpaceTimeModel STModel ∞ (restMassActualProductChartRead E e 1) U :=
    rest_mass_actual_product_chart_read_smooth E e 1 EC eI
  have sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s' U :=
    (contMDiff_subtype_val (I := STModel) (U := H.actualOutsideOpen)).comp_contMDiffOn sC₀
  have pull : EqOn G (actualCoordinatePull J G') U := by
    intro z hz
    change restMassActualNativeSpacetimeTensorPull s H.g z = actualCoordinatePull J G' z
    rw [read]
    exact rest_mass_actual_native_full_spacetime_pull_composes s' H.g J z
      ((sC (J z) (maps hz)).contMDiffAt (Uo.mem_nhds (maps hz))) J.contDiff.contDiffAt
  have inv := the_same_actual_adapted_metric_under_positive_clock_rescale_has_the_same_native_normal_divergence
    G G' J U U Uo Uo maps c cp clock GC HC GS HS GD HD GP HP pull (T x) xU
  rw [Jfix] at inv
  exact (gr x hx).trans ((Iff.of_eq (congrArg (fun a : ℝ => a = 0) inv.symm)).trans (hr x hx).symm)

end
end EMClassification.Tod3.RestHarmonic

#print axioms EMClassification.Tod3.RestHarmonic.the_one_original_stationary_maximal_flux_zero_is_invariant_under_its_genuine_positive_clock_normalization
