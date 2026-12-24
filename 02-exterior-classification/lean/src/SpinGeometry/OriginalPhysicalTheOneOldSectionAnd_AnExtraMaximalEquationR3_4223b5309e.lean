import C30RSeatSpin.OriginalPhysicalTheSameOldMaximalSectionKeepsItsActualStationaryFluxEquationInEveryGenuineSpatialRechartR3
import C30RSeatSpin.OriginalPhysicalTheSameOldHarmonicCartesianHeightTransportsItsOwnAnnularFirstAndSecondJetsBackWithoutChangingTheClockR2
import integration_tod3.RestActualNativeADMBookFullWindows

/-! At the end of the actual old maximal-graph construction, use the
one physical PDE already solved in the original graph's local rooms.
There is no new PDE to impose in an arbitrary end chart, and the
Cartesian weights are the derivatives of the one actual far height. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_same_old_original_section_with_its_one_actual_pointwise_maximal_equation_and_own_annular_height_jets_builds_the_native_ADM_Jacobi_book
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R T B : ℝ) (RP : D.productRadius≤R) (RD : D.cutRadius≤R)
    (eTarget : e.target={x | R<‖x‖}) (RT : R≤T) (B0 : 0≤B)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let σ := fun q=>(D.product (u q,q)).val
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀ q (w : TangentSpace CutModel q),w≠0→
      0<H.g (σ q) (mfderiv CutModel STModel σ q w) (mfderiv CutModel STModel σ q w)) →
    (∀ q : OrbitSpace H.flow H.outside,∃ a : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      q∈a.source ∧ ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
      sameOldPhysicalPointwiseMaximalFlux D.product u a D.a⁻¹ (a q)=0) →
    (∀ r>T,∀ y : SpaceModel,‖y‖=1→∀ i : Ix3,
      |normCutSpatialPartial (restScaledAnnularCentered v 0 r) y i|≤B ∧
        ∀ j : Ix3,|normCutSpatialPartial
          (fun z=>normCutSpatialPartial (restScaledAnnularCentered v 0 r) z i) y j|≤B) →
    ∃ K : RestMassActualOneGraphNativeADMBook H τ D u e,K.hasNativeWindows := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro σ v uC eC eI sp localSolve jets
  have Tp : 0≤T := (D.productRadiusPos.le.trans RP).trans RT
  have tail : {x : SpaceModel | T<‖x‖}⊆e.target := by
    rw [eTarget]
    intro x h
    exact RT.trans_lt h
  have height := the_real_old_harmonic_height_pays_its_native_exterior_slope_and_hessian_from_the_same_rescaled_annuli
    H τ D e u T B Tp tail uC eI jets
  have maximal (e' : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
      (a : ContMDiffOn CutModel NativeSpaceModel ∞ e' e'.source)
      (b : ContMDiffOn NativeSpaceModel CutModel ∞ e'.symm e'.target) :
      restMassActualOriginalProductGraphMaximalOnChart D.product u e' D.a⁻¹ :=
    the_same_original_old_section_solving_its_actual_flux_in_one_room_at_each_point_solves_it_in_every_genuine_end_chart
      D.product u D.a⁻¹ (inv_ne_zero D.a0.ne') uC D.productSmooth D.productInverseSmooth D.flow
      sp localSolve e' a b
  exact rest_mass_actual_produce_one_graph_same_native_ADM_book_with_windows H τ D u e R RP RD eTarget
    cut T B RT B0 uC eC eI sp maximal height

#print axioms the_same_old_original_section_with_its_one_actual_pointwise_maximal_equation_and_own_annular_height_jets_builds_the_native_ADM_Jacobi_book
end
end EMClassification.Tod3.RestHarmonic
