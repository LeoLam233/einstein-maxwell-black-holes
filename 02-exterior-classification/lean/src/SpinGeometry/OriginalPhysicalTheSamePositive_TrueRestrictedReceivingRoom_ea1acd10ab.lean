import C30RSeatSpin.OriginalPhysicalTheSameFinitePositiveWriterPaysExactlyBothGaussFormsAndTheStationaryCovectorOfItsActualFinalGraphR2
import C30RSeatSpin.OriginalPhysicalTheTruePositiveFiniteGraphClockFreeGramIsExactlyItsOriginalPhysicalFinalInducedMetricR2
import C30RSeatSpin.OriginalPhysicalTheSameActualPositiveFiniteGermReadsTheCanonicalGaussPairSlotAndItsTrueSectionConormalR2

/-! Use the one actual positive restriction of the signed finite
receiving room for all inputs to the inward seed. Restricting the
original quotient chart to an open room changes neither section
writer nor derivatives. Its Gram, Gauss electric/curvature and
stationary shift, conormal and pair-slot scalars are read together. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6900

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_actual_positive_finite_section_on_one_true_open_receiving_room_owns_its_Gram_both_Gauss_rows_shift_clock_and_its_original_pair_slot
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (O : Set SpaceModel) (oo : IsOpen O)
    (X : SpaceTimeModel→M) (j : SpaceModel→SpaceTimeModel)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel)
    (L : SpaceModel→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (C : SpaceModel→Ix4→ChartBilinear) (η : (m:M)→TVec m) (θ : ℝ)
    (Er Phi : SpaceModel→ℂ) (slot : OrbitSpace H.flow H.outside→ActualPairSlot) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let F := κ∘k.symm
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let V := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let U := fun y=>(1-Er y)/2
    let few := fun y=>1+B y (T y) (T y)
    let d := fun y=>Complex.normSq (U y)
    let J := fderiv ℝ j
    let N := fun q=> -(G (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)))
    let dt (y:SpaceModel) : SpaceTimeModel→L[ℝ]ℝ :=
      (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (F y)).comp (L y).toContinuousLinearMap
    let ν := fun y=>(L y).symm (η (F y))
    let G₀ := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    let H₀ := fun y=>actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (B y) (T y) (d y))
      (fun i=>J y (endUnitAxis i))
    let r := fun y v=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y v)
    let P := O∩k.target
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ j O →
    (∀y∈P,ContMDiffAt STModel STModel ∞ X (j y)) →
    (∀y∈P,F y=X (j y)) →
    (∀y∈P,(L y).toContinuousLinearMap=mfderiv STModel STModel X (j y)) →
    (∀y∈P,∀u v,B y u v=H.g (X (j y)) (L y u) (L y v)) →
    (∀y∈P,L y (T y)=D.a⁻¹ • H.T (X (j y))) →
    (∀y∈P,∀i a b,C y i a b=actualSameFinalOriginalFourPhysicalFormSlots H D θ (X (j y)) i
      (L y a) (L y b)) →
    (∀y∈P,Er y=knActualRawPhysicalMarkedErnst H D (X (j y)) ∧
      Phi y=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D (X (j y)) ∧
      U y≠0 ∧ few y≠0) →
    (∀q,G (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀v : SpaceModel,G (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=N q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re ∧ 0<N q) →
    ∀y∈P,
      H₀ y=restMassActualNativeSpatialSectionPull F G y ∧
      (dt y (T y)=1 ∧ ∀v,dt y (J y v)=0) ∧
      (G₀ y (ν y) (ν y)= -1 ∧ (∀v,G₀ y (ν y) (J y v)=0) ∧ 0< -(G₀ y (ν y) (T y))) ∧
      ((slot (k.symm y)).n= -(G₀ y (ν y) (T y)) ∧ (slot (k.symm y)).p= -(knActualReducedErnstValueAt (Er y)).re) ∧
      restMassActualNativeSpatialSectionPull F (fun m=>(V m).2) y=
        (fun i j=>trueFinitePairedElectricFormValue (U y) (Phi y) (few y) (C y)
          (r y (endUnitAxis i)) (r y (endUnitAxis j))) ∧
      restMassActualNativeSpatialSectionPull F (fun m=>(V m).1) y=
        (fun i j=>∑ a : Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients
          (U y) (Phi y) (few y) a*C y a (r y (endUnitAxis i)) (r y (endUnitAxis j))) ∧
      (fun i : Ix3=>G (F y) (D.a⁻¹ • H.T (F y)) (mfderiv NativeSpaceModel STModel F y (endUnitAxis i)))=
        (fun i=>B y (T y) (J y (endUnitAxis i))/few y) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ F G V U few d J N dt ν G₀ H₀ r P ss kb js xs event dx raw clock fields data unit normal cards
  let k₀ := (k.symm.restrOpen O oo).symm
  have inside (y : SpaceModel) (hy : y∈k₀.target) : y∈P :=
    ⟨(show y∈k.target ∧ y∈O from hy).2,(show y∈k.target ∧ y∈O from hy).1⟩
  have inPoly (y : SpaceModel) (hy : y∈P) : y∈k₀.target :=
    show y∈k.target ∧ y∈O from ⟨hy.2,hy.1⟩
  have k0s : ContMDiffOn NativeSpaceModel CutModel ∞ k₀.symm k₀.target :=
    kb.mono (fun y hy=>(inside y hy).2)
  have j0s : ContDiffOn ℝ ∞ j k₀.target := js.mono (fun y hy=>(inside y hy).1)
  have uread (y : SpaceModel) (hy : y∈P) : U y=(1-knActualRawPhysicalMarkedErnst H D (X (j y)))/2 :=
    congrArg (fun a : ℂ=>(1-a)/2) (data y hy).1
  have rawB (y : SpaceModel) (hy : y∈P) (u v : SpaceTimeModel) :
      B y u v=H.g (X (j y)) (mfderiv STModel STModel X (j y) u) (mfderiv STModel STModel X (j y) v) := by
    rw [←dx y hy]
    exact raw y hy u v
  have rawT (y : SpaceModel) (hy : y∈P) :
      mfderiv STModel STModel X (j y) (T y)=D.a⁻¹ • H.T (X (j y)) := by
    rw [←dx y hy]
    exact clock y hy
  have grams :=
    the_same_genuine_positive_finite_writer_identifies_its_clock_free_Gauss_Gram_as_the_true_original_induced_final_metric_without_any_boundary_clock
      H D σ sec k₀ X j B T d ss k0s j0s (fun y hy=>xs y (inside y hy)) (fun y hy=>event y (inside y hy))
      (fun y hy=>rawB y (inside y hy)) (fun y hy=>rawT y (inside y hy))
      (fun y hy=>⟨congrArg Complex.normSq (uread y (inside y hy)),(Complex.normSq_pos.mpr (data y (inside y hy)).2.2.1).ne',
        (data y (inside y hy)).2.2.2⟩)
  have rows :=
    the_actual_positive_finite_writer_reads_the_true_final_sections_native_Gauss_electric_curvature_and_Killing_covector_with_the_same_three_columns
      H D σ sec k₀ X j B T L C η θ U Phi ss k0s j0s (fun y hy=>xs y (inside y hy)) (fun y hy=>event y (inside y hy))
      (fun y hy=>dx y (inside y hy)) (fun y hy=>raw y (inside y hy)) (fun y hy=>clock y (inside y hy))
      (fun y hy=>fields y (inside y hy)) (fun y hy=>⟨uread y (inside y hy),(data y (inside y hy)).2⟩) unit normal
  intro y hy
  have hk0 := inPoly y hy
  have evt : F=ᶠ[𝓝 y] X∘j :=
    (k₀.open_target.eventually_mem hk0).mono (fun z hz=>event z (inside z hz))
  have er : Er y=knActualRawPhysicalMarkedErnst H D (F y) :=
    ((data y hy).1).trans (congrArg (knActualRawPhysicalMarkedErnst H D) (event y hy).symm)
  let q := k.symm y
  have card := cards q
  obtain ⟨cl,no,lap,erSlot⟩ :=
    the_same_genuine_positive_finite_section_germ_reads_its_true_physical_conormal_and_both_scalars_of_its_canonical_Gauss_pair_slot
      H D σ sec k y X j (B y) (T y) (η (F y)) (L y) (Er y) (slot q) ss
      (kb.contMDiffAt (k.open_target.mem_nhds hy.2)) (js.contDiffAt (oo.mem_nhds hy.1)) (xs y hy)
      (event y hy) evt (dx y hy) (rawB y hy) (rawT y hy) er (data y hy).2.2.1 (data y hy).2.2.2
      (unit q) (normal q) card.1 card.2.1 (card.1.symm ▸ card.2.2)
  exact ⟨grams y hk0,cl,no,⟨lap,erSlot⟩,rows y hk0⟩

#print axioms the_actual_positive_finite_section_on_one_true_open_receiving_room_owns_its_Gram_both_Gauss_rows_shift_clock_and_its_original_pair_slot
end
end EMClassification.Tod3.C30RSeatFlux
