import C30RTod5TheSameMatchedPhysicalTimeRetainsEveryTrueOriginalHarmonicCartesianDomainAndEveryInnerZeroEvent
import C30RSeatSpin.OriginalPhysicalTheActualUncutOldLimitNeedsOnlyItsOwnHarmonicAnnulusJetsToBuildOneNativeADMMassBookR3
import C30RSeatSpin.OriginalPhysicalTheSameOldHarmonicCartesianDecayJetsPayItsOwnUniformNativeAnnularADMMassInput
import C30RTod5TheOneActuallySolvedOriginalOldSectionPaysBothNativeHarmonicDecayJetsOnItsOwnUncutADMTailR4

/-! The old maximal graph uses the actual harmonic tail already chosen
by its matched ADM clock. The actual Cartesian decay feeds its natural
annular derivative book. No new outer coordinate or radius chart has
to be selected. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_the_same_actual_uncut_old_maximal_section_and_its_own_solved_harmonic_end_produce_the_native_ADM_and_Jacobi_book_without_external_height_jets
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H) (unit : D.a=1)
    (k : OpenPartialHomeomorph (C30RBase H) SpaceModel) (r : ℝ)
    (eAF : OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (AF : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains D k eAF r)
    (Tclock : M→ℝ) (Tread : ∀p : H.actualOutsideOpen,D.product.symm p=(Tclock p.val,H.actualOrbitProjection p))
    (u : C30RBase H→ℝ) (r₁ A : ℝ) (A₀ : 0≤A)
    (height : ∀y∈k.target,r₁<‖y‖→|u (k.symm y)|≤A) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let v := restMassActualOriginalGraphHarmonicHeight H τ D k u
    ContMDiff CutModel RModel ∞ u →
    (∀p : C30RBase H,c30rTod5CofinalNativeMaximalAt D Qe 1 p (c30rNativeHeight H u p)) →
    ∃ K : RestMassActualOneGraphNativeADMBook H τ D u k,K.hasNativeWindows := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro v uS law
  have rates := c30rTod5_the_same_actual_old_maximal_section_owns_its_first_two_native_ADM_decay_jets_on_the_whole_true_harmonic_end
    D Qe k r eAF AF Tclock Tread u r₁ A A₀ height uS law
  obtain ⟨R₀,_lt,rprod,rcut,kt,_log,kf,ki,events⟩ := AF
  obtain ⟨R,R₁,B,B₀,decay⟩ := rates
  let T := max R₀ R
  have T₀ : 0≤T := zero_le_one.trans (R₁.trans (le_max_right _ _))
  have ta : {x : SpaceModel|T<‖x‖}⊆k.target := by
    intro x hx
    rw [kt]
    exact (le_max_left R₀ R).trans_lt hx
  have bounds := the_actual_old_harmonic_height_owns_its_native_uniform_annular_jets_from_its_same_Cartesian_first_and_second_decay
    H τ D k u T B T₀ ta uS ki (fun x hx=>decay x ((le_max_right R₀ R).trans_lt hx))
  exact c30rTod5_the_actual_maximal_old_limit_and_its_own_harmonic_annular_jets_produce_the_native_ADM_and_Jacobi_book_without_extra_graph_assumptions
    D Qe unit u k R₀ T B rprod rcut kt (le_max_left _ _) B₀ events uS law kf ki bounds

#print axioms c30rTod5_the_same_actual_uncut_old_maximal_section_and_its_own_solved_harmonic_end_produce_the_native_ADM_and_Jacobi_book_without_external_height_jets
end
end EMClassification.Tod4
