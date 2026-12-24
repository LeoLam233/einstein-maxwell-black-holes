import C30RTod5OneCofinalOriginalHeightCarriesAllNativeMaximalGermsR3
import C30RTod5TheActualOldStationaryFluxIsOriginalMaximality
import C30RSeatSpin.OriginalPhysicalTheSameOldMaximalSectionKeepsItsActualStationaryFluxEquationInEveryGenuineSpatialRechartR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}

/-- The old equation in the cofinal maximal germ is precisely its own
spatial Euler flux, written in the same original local chart and same
unscaled stationary time. There is no new choice of a height or a room. -/
theorem c30rTod5_the_actual_old_cofinal_germ_pays_its_own_pointwise_stationary_flux_in_its_original_unit_clock
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (u : C30RBase H → ℝ) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ u →
    (∀ p : C30RBase H, c30rTod5CofinalNativeMaximalAt D Q 1 p (c30rNativeHeight H u p)) →
    ∀ p : C30RBase H,
      let e := chartAt SpaceModel p
      sameOldPhysicalPointwiseMaximalFlux D.product u e 1 (e p) = 0 := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro us law p e
  let h := c30rNativeHeight H u p
  let y := c30rModelCenter H p
  let z := c30rHeightPoint h y
  let G := c30rSourceMetric D p
  have yt : y∈(extChartAt CutModel p).target :=
    (extChartAt CutModel p).map_source (mem_extChartAt_source p)
  have hS : ContDiffAt ℝ ∞ h y := contMDiffAt_iff_contDiffAt.mp (us.contMDiffAt.comp y
    ((contMDiffOn_extChartAt_symm (I := CutModel) (n := ∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds yt)))
  have hD : DifferentiableAt ℝ h y := hS.differentiableAt (by simp)
  have hDD : DifferentiableAt ℝ (fderiv ℝ h) y :=
    ((hS.of_le (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have inside : c30rInsideSource H p z := by
    change (actualAxisRepack (c30rHeightPoint h y)).2 ∈ (extChartAt CutModel p).target
    rw [c30rHeightPoint_spatial]
    exact yt
  have g1 : c30rGSharpFromOriginal D Q p 1 = G := by
    have lam : c30rSourceLambda 1 = 0 := by norm_num [c30rSourceLambda]
    have dens (a : M) : actualPhysicalD H Q.a Q.b Q.ψ 1 a = 1 := by
      simp [actualPhysicalD, actualPhysicalChi, denominator]
    funext a
    have ratio : c30rSourceL D Q p 1 a = 1 := by
      unfold c30rSourceL
      rw [lam]
      simp [dens]
    unfold c30rGSharpFromOriginal horizontalSharpMetric horizontalSharpBase
    rw [ratio, lam, dens]
    simp [sharpC, sharpQ, G]
  have eq : c30rTrueSharpGraphEquation G h y := g1 ▸ (law p).1
  have pressure : 0<stationaryGraphPressure G (c30rHeightSlope h) z := g1 ▸ (law p).2
  have div := (c30rTod5_the_unchanged_original_metric_reads_its_own_stationary_R11_spatial_flux_as_the_genuine_normal_divergence
    D Q p h y hD hDD inside pressure).2
  change chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope h)) z = 0 at eq
  change chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope h)) z =
    (∑ i : Ix3, fderiv ℝ (c30rPulledSpatialFlux G h i) y (endUnitAxis i)) / chartVolumeDensity G z at div
  have volume : chartVolumeDensity G z ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (c30rPressure_forces_metric_nonsingular G _ z pressure).ne_zero)
  have flux : (∑ i : Ix3, fderiv ℝ (c30rPulledSpatialFlux G h i) y (endUnitAxis i)) = 0 := by
    have d := (div_eq_iff volume).mp (div.symm.trans eq)
    rwa [zero_mul] at d
  have writer : (fun a => (restMassActualProductChartRead D.product e 1 a).val) = c30rSourceRoom D p := by
    funext a
    change (D.product (1*a 0, e.symm (restActualGraphProjection a))).val =
      (D.product ((actualAxisRepack a).1, (extChartAt CutModel p).symm (actualAxisRepack a).2)).val
    rw [one_mul] <;> rfl
  have v : (fun a => (1:ℝ)⁻¹*u (e.symm a)) = h := by
    funext a
    change (1:ℝ)⁻¹ * u (e.symm a) = u (e.symm a)
    rw [inv_one, one_mul]
  have geom (a : SpaceModel) : restActualGraphTimeShear h (restTimeWrittenSlice 0 a) = c30rHeightPoint h a := by
    rw [rest_actual_graph_time_shear_really_translates, zero_add, c30rHeightPoint]
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · exact (rest_time_written_slice_reads _ _ (0:Ix3)).1
    · exact rest_actual_graph_projection_slice _ _
  unfold sameOldPhysicalPointwiseMaximalFlux
  simp only [writer, v, geom]
  exact flux

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_cofinal_germ_pays_its_own_pointwise_stationary_flux_in_its_original_unit_clock
