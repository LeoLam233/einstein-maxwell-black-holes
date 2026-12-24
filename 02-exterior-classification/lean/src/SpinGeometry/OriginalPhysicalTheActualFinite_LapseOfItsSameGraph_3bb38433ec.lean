import C30RSeatSpin.OriginalPhysicalATrueMaterialRimLapseTestsTheSameNativeBaseNormalByTheLiteralGraphGermR3
import C30RSeatSpin.OriginalPhysicalTheRetainedNativeComparisonSphereReadsItsSamePhysicalBaseNormalAndLapseR2

/-! Consume the real material meridian estimate directly in the
compact continuation: it bounds the literal native contact scalar
of this same stationary graph. No other graph or normal is chosen,
and no inverse spatial derivative is an input. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem c30rTod2_the_true_positive_meridian_base_normal_test_is_exactly_the_small_original_native_comparison_lapse_of_that_retained_graph
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph (C30RBase H) B) (p : C30RBase H) (pP : p∈P.source)
    (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (u : B→ℝ)
    (ad : (F.nativeSharp s).pressureAdmissible 0 u)
    (uc : ContDiffOn ℝ 2 (u∘(A.chart (P p)).symm) (A.chart (P p)).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1)
    (X : SpaceTimeModel→M) (J₀ : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (g : R→SpaceTimeModel) (q : R→SpaceModel) (U : Set R) (Uo : IsOpen U) (a : R) (aU : a∈U)
    (Xc : MDifferentiableAt STModel STModel X (J₀ (g a)))
    (gc : DifferentiableAt ℝ g a) (qc : DifferentiableAt ℝ q a) (η : ℝ) :
    letI := H.actualOrbitChartedSpace
    let x := P p
    let y := A.chart x x
    let w := u∘(A.chart x).symm
    let j := actualGraphTiltedRepackImmersion w
    let z := j y
    let G := (F.nativeSharp s).metricAt 0 x
    let pc := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x w
    let L := c30rTod2OriginalStationaryComparisonL D Qe s (P.symm x)
    let m := X (J₀ (g a))
    let J := (mfderiv STModel STModel X (J₀ (g a))).comp J₀
    y=(extChartAt CutModel p) p →
    G z=c30rGSharpFromOriginal D Qe p s z →
    q a=y →
    EqOn (X∘J₀∘g) (c30rSourceRoom D p∘j∘q) U →
    (∀ n : TVec m,c30rGlobalBaseTensor Qe s m n n= -1→
      (∀ v : R,c30rGlobalBaseTensor Qe s m n (J (fderiv ℝ g a v))=0) →
      |-c30rGlobalBaseTensor Qe s m n (H.T m)|<η) →
    |L^(1/3:ℝ)/Real.sqrt pc|<η := by
  letI := H.actualOrbitChartedSpace
  intro x y w j z G pc L m J yq read qy common test
  let z₀ := c30rSourceRoom D p z
  let D₀ := mfderiv STModel STModel (c30rSourceRoom D p) z
  let slope := actualFillingNativeGraphSlope A u x
  let nSharp := D₀ (stationaryGraphNormalCoord G slope z)
  let nBase := (c30rGlobalL Qe s z₀)^(-(1/3):ℝ) • nSharp
  obtain ⟨_,_,_,un,orth,lapse,_⟩ :=
    c30rTod2_the_same_retained_native_comparison_height_pays_its_exact_base_normal_and_physical_Killing_lapse_from_its_own_centered_pressure
      D Qe A F P p pP s ss u ad uc raw yq read
  have Ey : y∈(extChartAt CutModel p).target := yq.symm ▸ (extChartAt CutModel p).map_source (mem_extChartAt_source p)
  have inside : c30rInsideSource H p z := by
    change (actualAxisRepack (actualAxisRepack.symm (w y,y))).2∈(extChartAt CutModel p).target
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have Xz : j (q a)=z := congrArg j qy
  have Yc₀ : MDifferentiableAt STModel STModel (c30rSourceRoom D p) z :=
    (c30rSourceRoomSmooth D p z inside).mdifferentiableAt (by simp)
  have Yc : MDifferentiableAt STModel STModel (c30rSourceRoom D p) (j (q a)) := Xz.symm ▸ Yc₀
  have ay : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have du : DifferentiableAt ℝ w y := (uc.contDiffAt ((A.chart x).open_target.mem_nhds ay)).differentiableAt (by simp)
  have jd₀ : DifferentiableAt ℝ j y := by
    change DifferentiableAt ℝ (fun v=>actualAxisRepack.symm (w v,v)) y
    exact actualAxisRepack.symm.differentiableAt.comp y (du.prodMk differentiableAt_id)
  have jd : DifferentiableAt ℝ j (q a) := qy.symm ▸ jd₀
  have applyRate :=
    c30rTod2_the_same_true_spacetime_graph_germ_puts_every_native_unit_normal_in_the_original_material_lapse_test_without_a_spatial_inverse
      (c30rGlobalBaseTensor Qe s) H.T X (c30rSourceRoom D p) J₀ g j q U Uo a aU common Xc Yc gc jd qc η test
  rw [qy] at applyRate
  have rate : |-c30rGlobalBaseTensor Qe s z₀ nBase (H.T z₀)|<η := applyRate nBase un orth
  change -c30rGlobalBaseTensor Qe s z₀ nBase (H.T z₀)=L^(1/3:ℝ)/Real.sqrt pc at lapse
  rwa [lapse] at rate

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_true_positive_meridian_base_normal_test_is_exactly_the_small_original_native_comparison_lapse_of_that_retained_graph