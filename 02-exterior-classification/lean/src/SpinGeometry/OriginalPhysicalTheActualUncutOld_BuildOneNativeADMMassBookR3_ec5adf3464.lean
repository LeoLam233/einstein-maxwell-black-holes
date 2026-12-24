import C30RSeatSpin.OriginalPhysicalTheActualCofinalOldPressureMakesItsOwnUncutSectionSpacelikeForTheNativeADMMassBookR3
import C30RSeatSpin.OriginalPhysicalTheOldMaximalGermPaysItsOwnUnitClockSpatialFluxInItsOriginalChart
import C30RSeatSpin.OriginalPhysicalTheOneOldSectionAndItsActualAnnularEstimatesProduceItsNativeADMAndJacobiBookWithoutAnExtraMaximalEquationR3

namespace EMClassification.Tod4
open Set Filter Function Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}

/-- Feed the old cofinal maximal limit to its native ADM/Jacobi book.
Both the original spacelike Gram and the pointwise maximal equation in
its positive ADM-normalized chart are consequences of the actual old
germs. Its original two harmonic annular jets are the only additional
analytic decay used here; the actual ADM chart and its mark are unchanged. -/
theorem c30rTod5_the_actual_maximal_old_limit_and_its_own_harmonic_annular_jets_produce_the_native_ADM_and_Jacobi_book_without_extra_graph_assumptions
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H) (unit : D.a=1)
    (u : C30RBase H → ℝ) (e : OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (R T B : ℝ) (RP : D.productRadius≤R) (RD : D.cutRadius≤R)
    (eTarget : e.target={x | R<‖x‖}) (RT : R≤T) (B0 : 0≤B)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val =
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    ContMDiff CutModel RModel ∞ u →
    (∀ p : C30RBase H, c30rTod5CofinalNativeMaximalAt D Qe 1 p (c30rNativeHeight H u p)) →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀ r>T, ∀ y : SpaceModel, ‖y‖=1 → ∀ i : Ix3,
      |normCutSpatialPartial (restScaledAnnularCentered v 0 r) y i|≤B ∧
        ∀ j : Ix3, |normCutSpatialPartial
          (fun z=>normCutSpatialPartial (restScaledAnnularCentered v 0 r) z i) y j|≤B) →
    ∃ K : RestMassActualOneGraphNativeADMBook H τ D u e, K.hasNativeWindows := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro v uc maximal ec ei jets
  have sp := c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
    D Qe u uc maximal
  have canon := c30rTod5_the_actual_old_cofinal_germ_pays_its_own_pointwise_stationary_flux_in_its_original_unit_clock
    D Qe u uc maximal
  have localSolve (q : C30RBase H) : ∃ a : OpenPartialHomeomorph (C30RBase H) SpaceModel,
      q∈a.source ∧ ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
      sameOldPhysicalPointwiseMaximalFlux D.product u a D.a⁻¹ (a q)=0 := by
    let a := chartAt SpaceModel q
    have qa : q∈a.source := mem_chart_source SpaceModel q
    have aC : ContMDiffOn CutModel NativeSpaceModel ∞ a a.source :=
      contMDiffOn_chart (I := CutModel) (n := ∞) (x := q)
    have aI : ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target :=
      contMDiffOn_chart_symm (I := CutModel) (n := ∞) (x := q)
    refine ⟨a,qa,aC,aI,?_⟩
    simpa only [unit,inv_one] using (canon q)
  exact the_same_old_original_section_with_its_one_actual_pointwise_maximal_equation_and_own_annular_height_jets_builds_the_native_ADM_Jacobi_book
    H τ D u e R T B RP RD eTarget RT B0 cut uc ec ei sp localSolve jets

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_maximal_old_limit_and_its_own_harmonic_annular_jets_produce_the_native_ADM_and_Jacobi_book_without_extra_graph_assumptions
