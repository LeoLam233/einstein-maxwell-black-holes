import C30RSeatSpin.OriginalPhysicalTheActualPositiveWriterReadsTheWholeGlobalSharpMetricWithItsSamePulledSectionClockR2
import C30RSeatSpin.OriginalPhysicalTheFinalSectionClockAndItsClockFreeRankMetricUseExactlyTheSameUnitNormalWithTheTrueErnstLapseFactorR2
import _native_ldh_flux_15.C30RSeatFluxActualGraphClock
import _native_ldh_flux_15.C30RSeatFluxCompatFaceGram
import integration_tod3.RestActualNativeSpatialSectionAtlasForm

/-! The actual metric on the positive half of a finite crossing is the
clock-free Gram on the true three graph columns. It is not necessary
to extend the global late-section clock to the attached zero face:
the actual derivative of its fixed positive writer sends these
three directions to the already selected physical section. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance StationaryRicci StationaryTransform
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7100
set_option maxHeartbeats 8500000

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_same_genuine_positive_finite_writer_identifies_its_clock_free_Gauss_Gram_as_the_true_original_induced_final_metric_without_any_boundary_clock
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (X : SpaceTimeModel→M) (j : SpaceModel→SpaceTimeModel)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel) (d : SpaceModel→ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let F := κ∘k.symm
    let J := fderiv ℝ j
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ j k.target →
    (∀y∈k.target,ContMDiffAt STModel STModel ∞ X (j y)) →
    (∀y∈k.target,F y=X (j y)) →
    (∀y∈k.target,∀u v,B y u v=H.g (X (j y)) (mfderiv STModel STModel X (j y) u)
      (mfderiv STModel STModel X (j y) v)) →
    (∀y∈k.target,mfderiv STModel STModel X (j y) (T y)=D.a⁻¹ • H.T (X (j y))) →
    (∀y∈k.target,d y=Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D (X (j y)))/2) ∧
      d y≠0 ∧ 1+B y (T y) (T y)≠0) →
    ∀y∈k.target,
      actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (B y) (T y) (d y))
        (fun i=>J y (endUnitAxis i))=restMassActualNativeSpatialSectionPull F G y := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ F J G ss ks js xs event raw clock actualD y hy
  let q := k.symm y
  let m := κ q
  let X' : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel X (j y)
  let S' : SpaceModel→L[ℝ]SpaceTimeModel := mfderiv CutModel STModel κ q
  let W : SpaceModel→L[ℝ]SpaceModel := mfderiv NativeSpaceModel CutModel k.symm y
  let e : M→SpaceTimeModel→L[ℝ]ℝ := fun z=>mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) z
  let E : SpaceTimeModel→L[ℝ]ℝ := e m
  let e₀ : SpaceTimeModel→L[ℝ]ℝ := E.comp X'
  have ex : m=X (j y) := event y hy
  have germ : F=ᶠ[𝓝 y] X∘j := (k.open_target.eventually_mem hy).mono (fun p hp=>event p hp)
  have sm := (contMDiffAt_iff_contDiffAt.mpr (js.contDiffAt (k.open_target.mem_nhds hy)) :
    ContMDiffAt NativeSpaceModel STModel ∞ j y).mdifferentiableAt (by simp)
  have jm : mfderiv NativeSpaceModel STModel j y=J y := by rw [mfderiv_eq_fderiv]
  have jh : HasMFDerivAt NativeSpaceModel STModel j y (J y) := jm ▸ sm.hasMFDerivAt
  have dh : mfderiv NativeSpaceModel STModel F y=X'.comp (J y) :=
    (((xs y hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y jh |>.congr_of_eventuallyEq germ).mfderiv
  have ksm : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have wh : mfderiv NativeSpaceModel STModel F y=S'.comp W :=
    mfderiv_comp y (ksm.contMDiffAt.mdifferentiableAt (by simp))
      ((ks.contMDiffAt (k.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  obtain ⟨_,one,ann⟩ := from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact
    H D σ sec ss q
  have one₀ : e₀ (T y)=1 := by
    change E (X' (T y))=1
    rw [show X' (T y)=D.a⁻¹ • H.T (X (j y)) from clock y hy,←ex]
    exact one
  have zero (v : SpaceModel) : e₀ (J y v)=0 := by
    change (E.comp (X'.comp (J y))) v=0
    rw [←dh,wh]
    exact ann (W v)
  have sy (u v : SpaceTimeModel) : B y u v=B y v u := by
    rw [raw y hy u v,raw y hy v u]
    exact H.norm_original_g_is_symmetric_at_physical_tangents (X (j y)) _ _
  obtain ⟨dread,dn,hn⟩ := actualD y hy
  have sharp := each_actual_finite_positive_spacetime_writer_reads_the_whole_true_original_sharp_tensor_by_its_literally_composed_section_clock
    H D σ X (j y) (B y) (T y) (raw y hy) (clock y hy)
  obtain ⟨compare,stay,_,_⟩ :=
    the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
      (B y) (T y) e₀ (d y) dn hn one₀ sy
  ext i h
  let u := J y (endUnitAxis i)
  let v := J y (endUnitAxis h)
  change nativeOriginalEndCylinderRankForm (B y) (T y) (d y) u v=
    G m (mfderiv NativeSpaceModel STModel F y (endUnitAxis i))
      (mfderiv NativeSpaceModel STModel F y (endUnitAxis h))
  rw [dh]
  change _=G m (X' u) (X' v)
  have atWriter : G (X (j y)) (X' u) (X' v)=
      knActualOriginalSectionTransformedMetricCLM (B y) (T y) ((e (X (j y))).comp X') (d y) u v := by
    rw [dread]
    exact sharp u v
  have eventClock : (e (X (j y))).comp X'=e₀ :=
    congrArg (fun z : M=>(e z).comp X') ex.symm
  have pair : G m (X' u) (X' v)=
      knActualOriginalSectionTransformedMetricCLM (B y) (T y) e₀ (d y) u v :=
    (congrArg (fun z : M=>G z (X' u) (X' v)) ex).trans
      (atWriter.trans (congrArg (fun t=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) t (d y) u v) eventClock))
  rw [pair,compare,stay u (zero _),stay v (zero _)]

#print axioms the_same_genuine_positive_finite_writer_identifies_its_clock_free_Gauss_Gram_as_the_true_original_induced_final_metric_without_any_boundary_clock
end
end EMClassification.Tod3.C30RSeatFlux
