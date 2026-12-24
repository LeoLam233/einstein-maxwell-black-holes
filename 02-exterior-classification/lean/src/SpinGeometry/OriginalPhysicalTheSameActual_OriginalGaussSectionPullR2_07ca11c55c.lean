import C30RSeatSpin.OriginalPhysicalTheSameTrueSignedLorentzGraphMakesItsOwnRegularMetricRoomAndPhysicalCopyWithoutAnySeparateSpatialGramR2
import C30RSeatSpin.OriginalPhysicalTheActualFiniteCrossingAndItsLiteralPositiveGaussChartsAreCompatibleThroughOnePhysicalSectionR2

/-! The same positive finite section can be read in its actual
quotient chart or as the original spacetime writer on its signed
coordinate graph. On the genuine positive open set these are
the same events, so their true derivatives, and thus their
physical spatial Gram, agree. This creates the comparison input
of the signed Spin double without supplying a second spatial metric. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem the_same_actual_finite_writer_and_its_original_positive_section_have_the_identical_induced_Gauss_metric_in_the_true_chart
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
    (k : OpenPartialHomeomorph Q SpaceModel) (S : Q→M)
    (X : SpaceTimeModel→M) (w : SpaceModel→ℝ)
    (G : Cov2) (g : MetricField M) (ws : ContDiffOn ℝ ∞ w k.target) :
    let J := actualStationaryGraphWrittenInclusion w
    (∀ y∈k.target,ContMDiffAt STModel STModel ∞ X (J y)) →
    (∀ y∈k.target,S (k.symm y)=X (J y)) →
    (∀ y∈k.target,∀ a b,chartB G (J y) a b=
      g (X (J y)) (mfderiv STModel STModel X (J y) a) (mfderiv STModel STModel X (J y) b)) →
    ∀ y∈k.target,actualStationaryGraphWrittenMetric G w y=
      restMassActualNativeSpatialSectionPull (S ∘ k.symm) g y := by
  intro J XC eq pull y hy
  have Js : ContDiffOn ℝ ∞ J k.target :=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (ws.prodMk contDiffOn_id)
  have jM : ContMDiffAt NativeSpaceModel STModel ∞ J y :=
    contMDiffAt_iff_contDiffAt.mpr (Js.contDiffAt (k.open_target.mem_nhds hy))
  have jD : MDifferentiableAt NativeSpaceModel STModel J y := jM.mdifferentiableAt (by simp)
  have XD := (XC y hy).mdifferentiableAt (by simp)
  have jRead : mfderiv NativeSpaceModel STModel J y=fderiv ℝ J y := by rw [mfderiv_eq_fderiv]
  have jHas : HasMFDerivAt NativeSpaceModel STModel J y (fderiv ℝ J y) :=
    (congrArg (fun F : SpaceModel→L[ℝ]SpaceTimeModel =>
      HasMFDerivAt NativeSpaceModel STModel J y F) jRead).mp jD.hasMFDerivAt
  have h : HasMFDerivAt NativeSpaceModel STModel (X ∘ J) y
      ((mfderiv STModel STModel X (J y)).comp (fderiv ℝ J y)) :=
    XD.hasMFDerivAt.comp y jHas
  have same : (S ∘ k.symm)=ᶠ[𝓝 y](X ∘ J) := by
    filter_upwards [k.open_target.mem_nhds hy] with x hx
    exact eq x hx
  have d : mfderiv NativeSpaceModel STModel (S ∘ k.symm) y=
      (mfderiv STModel STModel X (J y)).comp (fderiv ℝ J y) :=
    (h.congr_of_eventuallyEq same).mfderiv
  ext i j
  change chartB G (J y) (fderiv ℝ J y (endUnitAxis i)) (fderiv ℝ J y (endUnitAxis j))=
    g (S (k.symm y))
      (mfderiv NativeSpaceModel STModel (S ∘ k.symm) y (endUnitAxis i))
      (mfderiv NativeSpaceModel STModel (S ∘ k.symm) y (endUnitAxis j))
  rw [d,eq y hy]
  exact pull y hy _ _

#print axioms the_same_actual_finite_writer_and_its_original_positive_section_have_the_identical_induced_Gauss_metric_in_the_true_chart
end
end EMClassification.Tod3.SpinEnd
