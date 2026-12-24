import C30RSeatSpin.OriginalPhysicalTheSamePositiveFiniteGraphReadsItsExactTwoOriginalGaussRowsInTheActualSignedWriterR2
import C30RSeatSpin.OriginalPhysicalTheActualPositiveFiniteWriterCarriesTheSameFinalGaussNormalClockAndStationaryCovectorR3
import integration_tod3.RestActualNativeSpatialSectionAtlasForm

/-! The graph comparison is on the genuine positive open subset.
Both corrected Gauss two-forms and the true stationary one-form are
the original pulls of the same physical final section there. Keeping
the forward spacetime derivative fixes the graph columns and the
clocked shift; the formula is not a substitute made from a second
lapse or independent rotation. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance StationaryRicci StationaryTransform
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_actual_positive_finite_writer_reads_the_true_final_sections_native_Gauss_electric_curvature_and_Killing_covector_with_the_same_three_columns
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (X : SpaceTimeModel→M) (j : SpaceModel→SpaceTimeModel)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel)
    (L : SpaceModel→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (C : SpaceModel→Ix4→ChartBilinear) (η : (m:M)→TVec m) (θ : ℝ)
    (U Φ : SpaceModel→ℂ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let F := κ ∘ k.symm
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let Q := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let J := fderiv ℝ j
    let r := fun y v=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y v)
    let h := fun y=>1+B y (T y) (T y)
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ j k.target →
    (∀y∈k.target,ContMDiffAt STModel STModel ∞ X (j y)) →
    (∀y∈k.target,F y=X (j y)) →
    (∀y∈k.target,(L y).toContinuousLinearMap=mfderiv STModel STModel X (j y)) →
    (∀y∈k.target,∀u v,B y u v=H.g (X (j y)) (L y u) (L y v)) →
    (∀y∈k.target,L y (T y)=D.a⁻¹ • H.T (X (j y))) →
    (∀y∈k.target,∀i a b,C y i a b=actualSameFinalOriginalFourPhysicalFormSlots H D θ (X (j y)) i
      (L y a) (L y b)) →
    (∀y∈k.target,U y=(1-knActualRawPhysicalMarkedErnst H D (X (j y)))/2 ∧
      Φ y=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D (X (j y)) ∧ U y≠0 ∧ h y≠0) →
    (∀q,G (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀v : SpaceModel,G (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    ∀y∈k.target,
      restMassActualNativeSpatialSectionPull F (fun m=>(Q m).2) y=
        (fun i j=>trueFinitePairedElectricFormValue (U y) (Φ y) (h y) (C y)
          (r y (endUnitAxis i)) (r y (endUnitAxis j))) ∧
      restMassActualNativeSpatialSectionPull F (fun m=>(Q m).1) y=
        (fun i j=>∑ i' : Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients
          (U y) (Φ y) (h y) i'*C y i' (r y (endUnitAxis i)) (r y (endUnitAxis j))) ∧
      (fun i : Ix3=>G (F y) (D.a⁻¹ • H.T (F y)) (mfderiv NativeSpaceModel STModel F y (endUnitAxis i)))=
        (fun i=>B y (T y) (J y (endUnitAxis i))/h y) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ F G Q J r h ss ks js xs event dX raw rot form constants unit normal y hy
  let q := k.symm y
  let m := κ q
  let DX := mfderiv STModel STModel X (j y)
  let W := mfderiv NativeSpaceModel CutModel k.symm y
  have ex : m=X (j y) := event y hy
  have xd : (L y).toContinuousLinearMap=DX := dX y hy
  have bys : ContDiffAt ℝ ∞ j y := js.contDiffAt (k.open_target.mem_nhds hy)
  have ci : ContMDiffAt NativeSpaceModel CutModel ∞ k.symm y :=
    ks.contMDiffAt (k.open_target.mem_nhds hy)
  have ev : F=ᶠ[𝓝 y] X∘j :=
    (k.open_target.eventually_mem hy).mono (fun z hz=>event z hz)
  have bg (u v : SpaceTimeModel) : B y u v=H.g m (DX u) (DX v) := by
    rw [ex,←xd]
    exact raw y hy u v
  have ty : DX (T y)=D.a⁻¹ • H.T m := by rw [ex,←xd];exact rot y hy
  have cy (i : Ix4) (u v : SpaceTimeModel) :
      C y i u v=actualSameFinalOriginalFourPhysicalFormSlots H D θ m i (DX u) (DX v) := by
    rw [ex,←xd]
    exact form y hy i u v
  obtain ⟨up,ph,un,hn⟩ := constants y hy
  rw [←ex] at up ph
  have un' : (1-knActualRawPhysicalMarkedErnst H D m)/2≠0 := up ▸ un
  obtain ⟨col,read⟩ := the_same_actual_finite_graph_event_reads_its_unmodified_original_Gauss_curvature_and_electric_rows_in_the_actual_signed_writer
    H D σ sec k y X j bys (xs y hy) (B y) (T y) (C y) θ ss ci ev bg ty cy un'
  have hκ : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have dy : mfderiv NativeSpaceModel STModel F y=(mfderiv CutModel STModel κ q).comp W :=
    mfderiv_comp y (hκ.contMDiffAt.mdifferentiableAt (by simp)) (ci.mdifferentiableAt (by simp))
  have jpair (v : SpaceModel) : L y (J y v)=mfderiv CutModel STModel κ q (W v) := by
    have hc := (col v).symm
    change DX (J y v)=mfderiv NativeSpaceModel STModel F y v at hc
    rw [←xd,dy] at hc
    exact hc
  have pull (u v : SpaceTimeModel) :
      B y u v=H.g (X (j y)) (mfderiv STModel STModel X (j y) u) (mfderiv STModel STModel X (j y) v) := by
    change B y u v=H.g (X (j y)) (DX u) (DX v)
    rw [←xd]
    exact raw y hy u v
  have origT : mfderiv STModel STModel X (j y) (T y)=D.a⁻¹ • H.T (X (j y)) := by
    change DX (T y)=_
    rw [←xd]
    exact rot y hy
  have phys :=
    the_same_actual_positive_finite_writer_keeps_the_original_final_normal_clock_and_true_Gauss_shift_on_its_three_graph_columns
      H D σ sec q X (j y) (B y) (T y) (η m) (L y) (J y) W
      ss ex.symm xd pull origT jpair un' hn (unit q) (normal q)
  refine ⟨?_,?_,?_⟩
  · ext i j'
    rw [up,ph]
    exact (read (endUnitAxis i) (endUnitAxis j')).2
  · ext i j'
    rw [up,ph]
    exact (read (endUnitAxis i) (endUnitAxis j')).1
  · funext i
    rw [dy]
    exact phys.2.2.2.2.2 (endUnitAxis i)

#print axioms the_actual_positive_finite_writer_reads_the_true_final_sections_native_Gauss_electric_curvature_and_Killing_covector_with_the_same_three_columns
end
end EMClassification.Tod3.C30RSeatFlux
