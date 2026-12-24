import C30RSeatSpin.OriginalPhysicalTheSamePositiveFiniteGaussGermSuppliesAllOfItsLiteralRowsOnAnyTrueRestrictedReceivingRoom
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

/-! The positive spacetime differential is invertible because its pull
gives the already measured nondegenerate zero-parameter metric. No
independent derivative, time vector or positive-page field is installed. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6900

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem c30rTod2_the_original_positive_event_and_its_actual_sharp_nondegenerate_tensor_pay_every_native_inward_Gauss_read_on_the_same_receiving_chart
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (O : Set SpaceModel) (oo : IsOpen O)
    (X : SpaceTimeModel→M) (j : SpaceModel→SpaceTimeModel)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel)
    (A:Cov2)(gSharp:MetricField M)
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
    let P := O∩k.target
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ j O →
    (∀y∈P,ContMDiffAt STModel STModel ∞ X (j y)) →
    (∀y∈P,F y=X (j y)) →
    (∀y∈P,IsUnit (A (j y)).det ∧ ∀u v,chartB A (j y) u v=gSharp (X (j y))
      (mfderiv STModel STModel X (j y) u) (mfderiv STModel STModel X (j y) v)) →
    (∀y∈P,∀u v,B y u v=H.g (X (j y)) (mfderiv STModel STModel X (j y) u) (mfderiv STModel STModel X (j y) v)) →
    (∀y∈P,mfderiv STModel STModel X (j y) (T y)=D.a⁻¹ • H.T (X (j y))) →
    (∀y∈P,∀i a b,C y i a b=actualSameFinalOriginalFourPhysicalFormSlots H D θ (X (j y)) i
      (mfderiv STModel STModel X (j y) a) (mfderiv STModel STModel X (j y) b)) →
    (∀y∈P,Er y=knActualRawPhysicalMarkedErnst H D (X (j y)) ∧
      Phi y=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D (X (j y)) ∧
      U y≠0 ∧ few y≠0) →
    (∀q,G (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀v : SpaceModel,G (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=N q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re ∧ 0<N q) →
    ∃L:SpaceModel→SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    (∀y∈P,(L y).toContinuousLinearMap=mfderiv STModel STModel X (j y)) ∧
    let dt (y:SpaceModel) : SpaceTimeModel→L[ℝ]ℝ :=
      (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (F y)).comp (L y).toContinuousLinearMap
    let ν := fun y=>(L y).symm (η (F y))
    let G₀ := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    let H₀ := fun y=>actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (B y) (T y) (d y))
      (fun i=>J y (endUnitAxis i))
    let r := fun y v=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y v)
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
  classical
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ F G V U few d J N P ss kb js xin evt rank raw clk frows data unit normal cards
  let D₀(y:SpaceModel):SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel X (j y)
  have inj(y:SpaceModel)(hy:y∈P):Injective (D₀ y):=by
    intro u v eq
    apply horizon_chartB_injective_of_det A (j y) (rank y hy).1
    ext b
    change chartB A (j y) u b=chartB A (j y) v b
    rw [(rank y hy).2 u b,(rank y hy).2 v b]
    exact congrArg (fun x=>gSharp (X (j y)) x (D₀ y b)) eq
  have bij(y:SpaceModel)(hy:y∈P):Bijective (D₀ y):=
    ⟨inj y hy,(LinearMap.injective_iff_surjective (f:=(D₀ y).toLinearMap)).mp (inj y hy)⟩
  let L(y:SpaceModel):SpaceTimeModel≃L[ℝ]SpaceTimeModel:=
    if hy:y∈P then (LinearEquiv.ofBijective (D₀ y).toLinearMap (bij y hy)).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have eq(y:SpaceModel)(hy:y∈P):(L y).toContinuousLinearMap=D₀ y:=by
    dsimp only [L]
    rw [dif_pos hy]
    exact ContinuousLinearMap.ext (fun _=>rfl)
  have eval(y:SpaceModel)(hy:y∈P)(v:SpaceTimeModel):
      L y v=mfderiv STModel STModel X (j y) v:=
    congrArg (fun C:SpaceTimeModel→L[ℝ]SpaceTimeModel=>C v) (eq y hy)
  refine ⟨L,eq,?_⟩
  exact the_actual_positive_finite_section_on_one_true_open_receiving_room_owns_its_Gram_both_Gauss_rows_shift_clock_and_its_original_pair_slot
    H D σ sec k O oo X j B T L C η θ Er Phi slot ss kb js xin evt eq
    (fun y hy u v=>by rw [eval y hy u,eval y hy v];exact raw y hy u v)
    (fun y hy=>by rw [eval y hy];exact clk y hy)
    (fun y hy i a b=>by rw [eval y hy a,eval y hy b];exact frows y hy i a b)
    data unit normal cards

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_original_positive_event_and_its_actual_sharp_nondegenerate_tensor_pay_every_native_inward_Gauss_read_on_the_same_receiving_chart
