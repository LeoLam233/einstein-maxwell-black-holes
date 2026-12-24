import C30RSeatSpin.OriginalPhysicalTheSameSignedSharpFieldAndItsActualRegularScaleWriteTheMeasuredFiniteGaussGramWithoutEquatingAmbientMetricsR4
import C30RSeatSpin.OriginalPhysicalTheSameEvenScaledFiniteGaussTensorInheritsTheActualSharpNormalsAndBuildsItsOriginalSpinCopyR2
import C30RSeatSpin.OriginalPhysicalTheActualFiniteCrossingAndItsLiteralPositiveGaussChartsAreCompatibleThroughOnePhysicalSectionR2

/-! The signed physical limit roof, not an independent boundary solution,
supplies the local Spin reflection room. The original four-dimensional
fields both travel under the same original writer. Their even conformal
ratio is only used to compare the actual section's three-dimensional
Gram, and does not identify unrelated ambient tensors. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S] [TopologicalSpace X]

theorem the_true_finite_signed_limit_roof_and_same_original_stationary_writer_produce_one_actual_positive_Gauss_reflection_room
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ}
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit : D.a=1) (ea : D.electric=Qe.a) (eb : D.magnetic=Qe.b) (et : D.twist=Qe.ψ)
    (σ : C30RBase H→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (π : U≃ₜ(C30RBase H))
    (e : OpenPartialHomeomorph X SpaceModel) (ρ : X≃ₜ X)
    (keep : ∀x∈e.source,ρ x∈e.source)
    (coord : ∀x∈e.source,e (ρ x)=actualGraphFaceReflect (e x))
    (F : SpaceTimeModel→M) (h : SpaceModel→ℝ) (hs : ContDiffOn ℝ ∞ h e.target)
    (O : Set SpaceTimeModel) (B : SpaceTimeModel→ChartBilinear) (A : Cov2)
    (T : SpaceTimeModel→SpaceTimeModel) (K : SpaceTimeModel)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O)
    (as : ∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) O)
    (turnK : actualFaceReflectLinear K= -K)
    (turnT : ∀z∈O,T (actualFaceReflectLinear z)=actualFaceReflectLinear (T z))
    (turnB : ∀z∈O,∀v w,B (actualFaceReflectLinear z) (actualFaceReflectLinear v) (actualFaceReflectLinear w)=B z v w)
    (turnA : actualGraphFaceMetricPull A=A)
    (time : ∀z∈O,B z K K<0 ∧ chartB A z K K<0)
    (safe : ∀z∈O,0<1+B z (T z) (T z))
    (margin : ∀x∈H.outside,c30rOriginalF H x<1)
    (n : SpaceModel→SpaceTimeModel) :
    letI := H.actualOrbitChartedSpace
    let k:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π e
    let J:=actualStationaryGraphWrittenInclusion h
    let κ:=fun p=>(σ p).val
    let gSharp:=c30rGlobalSharpTensor Qe 0
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    MapsTo J e.target O →
    (∀y∈k.target,ContMDiffAt STModel STModel ∞ F (J y)) →
    (∀y∈k.target,κ (k.symm y)=F (J y)) →
    (∀y∈k.target,let z:=J y
      ∀a b,B z a b=H.g (F z) (mfderiv STModel STModel F z a) (mfderiv STModel STModel F z b)) →
    (∀y∈k.target,let z:=J y
      ∀a b,chartB A z a b=gSharp (F z) (mfderiv STModel STModel F z a) (mfderiv STModel STModel F z b)) →
    (∀y∈k.target,let z:=J y; mfderiv STModel STModel F z (T z)=H.T (F z)) →
    (∀y∈e.target,h (actualGraphFaceReflect y)= -h y) →
    (∀y∈e.target,∃E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,chartB A (J y) a b=graphMinkowskiPair (E a) (E b)) →
    (∀y∈e.target,chartB A (J y) (n y) (n y)= -1 ∧
      ∀v,chartB A (J y) (n y) (fderiv ℝ J y v)=0) →
    ∃W:ActualSpinMetricDoubleRoom X,
      W.chart=e ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart)
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).symm
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).target ∧
      (∀y∈k.target,W.gram y=restMassActualNativeSpatialSectionPull (κ∘k.symm) g y) ∧
      (∀y∈W.chart.target,∀i j,W.gram y i j=W.gram y j i) ∧
      (∀y∈W.chart.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (W.gram y) v) ∧
      (∀x∈W.chart.source,W.compatibleAt (W.copy ρ) x ∧
        (actualSpatialTransferMatrix (fderiv ℝ (W.chart∘ρ∘W.chart.symm) (W.chart x))).det= -1) := by
  letI:=H.actualOrbitChartedSpace
  intro k J κ gSharp g σs kf kb into Fs hit base sharp push odd lor norm
  have subset : k.target⊆e.target := fun _ y=>y.1
  let q:=fun z=>1+B z (T z) (T z)
  let b:=fun z=>B z K K-((2+B z (T z) (T z))/(q z)^2)*(B z (T z) K*B z (T z) K)
  let c:=fun z=>(chartB A z K K/(q z*b z))^2
  let G:Cov2:=fun z i j=>c z*A z i j
  obtain ⟨_,cp,_,Gs,even,bilinear⟩:=
    the_same_signed_finite_regular_sharp_and_original_metric_reads_give_an_even_smooth_positive_Gauss_scale_and_preserve_the_actual_copied_tensor
      O B A T K bs ts as turnK turnT turnB turnA time safe
  obtain ⟨_,_,positive⟩:=
    the_genuine_signed_canonical_sharp_field_and_the_same_positive_finite_section_write_the_actual_M177_Gauss_Gram_with_no_ambient_tensor_identification
      H D Qe unit ea eb et σ sec k F h (hs.mono subset) O B A T K bs ts as turnK turnT turnB turnA time safe margin
      σs kb (fun _ hy=>into (subset hy)) Fs hit base sharp push
  obtain ⟨W,chart,gram,sym,pos,copy⟩:=
    the_same_actual_positive_even_Gauss_scale_uses_its_physical_sharp_graphs_existing_unit_normal_and_produces_the_original_signed_Spin_room
      e ρ keep coord A G c h O Gs hs n into cp (fun z _ v w=>bilinear z v w)
      (fun y hy=>even (J y) (into hy)) odd lor norm
  have kbW : ContMDiffOn NativeSpaceModel CutModel ∞ (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).symm
      (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).target := by rw [chart]; exact kb
  have kfW : ContMDiffOn CutModel NativeSpaceModel ∞ (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart)
      (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).source := by rw [chart]; exact kf
  refine ⟨W,chart,kfW,kbW,?_,?_,?_,copy⟩
  · intro y hy
    exact (congrFun gram y).trans (positive y hy).2
  · rw [chart]
    exact sym
  · rw [chart]
    exact pos

#print axioms the_true_finite_signed_limit_roof_and_same_original_stationary_writer_produce_one_actual_positive_Gauss_reflection_room
end
end EMClassification.Tod3.C30RSeatFlux
