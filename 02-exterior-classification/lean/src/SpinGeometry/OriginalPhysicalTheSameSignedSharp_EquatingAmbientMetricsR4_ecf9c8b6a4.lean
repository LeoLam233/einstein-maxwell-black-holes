import C30RSeatSpin.OriginalPhysicalTheSameZeroSharpAndFinalGaussMetricsHaveTheExactEvenRecoverableScaleOnTheOriginalGraphR4
import C30RSeatSpin.OriginalPhysicalTheSameTwoSignedFiniteMetricsProduceTheEvenGaussScaleWithoutAnEvenErnstExtensionR3
import C30RSeatSpin.OriginalPhysicalTheSameActualPositiveFiniteEventsMakeTheSignedGraphGramExactlyTheOriginalGaussSectionPullR2

/-! In the same true positive finite flight, the auxiliary sharp field
is already measured by the original physical writer. The actual M177
tensor is only conformal to it *on the graph tangents*. The even scale
is found in the two genuine four-dimensional regular metrics. It gives
the measured spatial Gauss Gram on the original positive half and
a reflected smooth extension on the same signed room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinEnd Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_genuine_signed_canonical_sharp_field_and_the_same_positive_finite_section_write_the_actual_M177_Gauss_Gram_with_no_ambient_tensor_identification
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ}
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit : D.a=1) (ea : D.electric=Qe.a) (eb : D.magnetic=Qe.b) (et : D.twist=Qe.ψ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (X : SpaceTimeModel→M) (w : SpaceModel→ℝ) (ws : ContDiffOn ℝ ∞ w k.target)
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
    (margin : ∀x∈H.outside,c30rOriginalF H x<1) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let J:=actualStationaryGraphWrittenInclusion w
    let κ:=fun p=>(σ p).val
    let q:=fun z=>1+B z (T z) (T z)
    let b:=fun z=>B z K K-((2+B z (T z) (T z))/(q z)^2)*(B z (T z) K*B z (T z) K)
    let c:=fun z=>(chartB A z K K/(q z*b z))^2
    let G : Cov2:=fun z i j=>c z*A z i j
    let gSharp := c30rGlobalSharpTensor Qe 0
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    MapsTo J k.target O →
    (∀y∈k.target,ContMDiffAt STModel STModel ∞ X (J y)) →
    (∀y∈k.target,κ (k.symm y)=X (J y)) →
    (∀y∈k.target,let z:=J y
      ∀a b,B z a b=H.g (X z) (mfderiv STModel STModel X z a) (mfderiv STModel STModel X z b)) →
    (∀y∈k.target,let z:=J y
      ∀a b,chartB A z a b=gSharp (X z) (mfderiv STModel STModel X z a) (mfderiv STModel STModel X z b)) →
    (∀y∈k.target,let z:=J y
      mfderiv STModel STModel X z (T z)=H.T (X z)) →
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O) ∧
    (∀z∈O,actualGraphFaceMetricPull G z=G z) ∧
    ∀y∈k.target,
      c (J y)=(c30rGlobalL Qe 0 (κ (k.symm y)))^(2/3:ℝ) ∧
      actualStationaryGraphWrittenMetric G w y=restMassActualNativeSpatialSectionPull (κ∘k.symm) g y := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro J κ q b c G gSharp g σS kb into Xs hits base sharp vel
  have signed :=
    the_same_signed_finite_regular_sharp_and_original_metric_reads_give_an_even_smooth_positive_Gauss_scale_and_preserve_the_actual_copied_tensor
      O B A T K bs ts as turnK turnT turnB turnA time safe
  obtain ⟨_,_,_,gS,gR,pair⟩:=signed
  have writeSharp :=
    the_same_actual_finite_writer_and_its_original_positive_section_have_the_identical_induced_Gauss_metric_in_the_true_chart
      k κ X w A gSharp ws Xs hits sharp
  have ss : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp σS
  refine ⟨gS,gR,?_⟩
  intro y hy
  let p:=k.symm y
  let x:=κ p
  let z:=J y
  let DX : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel X z
  have points : x=X z := hits y hy
  have old (u v : SpaceTimeModel) : (H.g x : ChartBilinear) (DX u) (DX v)=B z u v := by
    calc
      _=(H.g (X z) : ChartBilinear) (DX u) (DX v) :=
        congrArg (fun e : M=>(H.g e : ChartBilinear) (DX u) (DX v)) points
      _=_ := (base y hy u v).symm
  have new (u v : SpaceTimeModel) : (gSharp x : ChartBilinear) (DX u) (DX v)=chartB A z u v := by
    calc
      _=(gSharp (X z) : ChartBilinear) (DX u) (DX v) :=
        congrArg (fun e : M=>(gSharp e : ChartBilinear) (DX u) (DX v)) points
      _=_ := (sharp y hy u v).symm
  have TT : (H.T x : SpaceTimeModel)=DX (T z) :=
    (congrArg (fun e : M=>(H.T e : SpaceTimeModel)) points).trans (vel y hy).symm
  have Kneg : (H.g x : ChartBilinear) (DX K) (DX K)<0 :=
    (old K K).symm ▸ (time z (into hy)).1
  let a : ChartBilinear := H.g x
  let v : SpaceTimeModel := H.T x
  let l := 1+a v v
  let rank := a (DX K) (DX K)-((2+a v v)/l^2)*(a v (DX K)*a v (DX K))
  let fac := ((gSharp x : ChartBilinear) (DX K) (DX K)/(l*rank))^2
  have readA (u t : SpaceTimeModel) : a (DX u) (DX t)=B z u t := old u t
  have readT : v=DX (T z) := TT
  have scale : fac=c z := by
    change ((gSharp x : ChartBilinear) (DX K) (DX K)/(l*rank))^2=c z
    dsimp only [l,rank]
    rw [readT,new K K,readA K K,readA (T z) (T z),readA (T z) K] <;> rfl
  obtain ⟨_,equals,_,relative⟩ :=
    the_actual_final_section_tangents_keep_the_same_canonical_zero_sharp_metric_times_its_exact_scale_recovered_from_any_true_regular_timelike_column
      H D Qe unit ea eb et σ sec p (DX K) σS (margin x (σ p).property) Kneg
  refine ⟨scale.symm.trans equals,?_⟩
  let L := mfderiv NativeSpaceModel CutModel k.symm y
  let S := mfderiv CutModel STModel κ p
  have composed : mfderiv NativeSpaceModel STModel (κ∘k.symm) y=S.comp L :=
    mfderiv_comp y (ss.contMDiffAt.mdifferentiableAt (by simp))
      ((kb.contMDiffAt (k.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  ext i j
  let aᵢ := endUnitAxis i
  let aⱼ := endUnitAxis j
  change chartB G z (fderiv ℝ J y aᵢ) (fderiv ℝ J y aⱼ)=
    g x (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aᵢ)
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aⱼ)
  have AJ : chartB A z (fderiv ℝ J y aᵢ) (fderiv ℝ J y aⱼ)=
      gSharp x (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aᵢ)
        (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aⱼ) :=
    congrArg (fun G : Matrix Ix3 Ix3 ℝ=>G i j) (writeSharp y hy)
  have rel := relative (L aᵢ) (L aⱼ)
  change (g x : ChartBilinear) (S (L aᵢ)) (S (L aⱼ))=
    fac*(gSharp x : ChartBilinear) (S (L aᵢ)) (S (L aⱼ)) at rel
  calc
    _=c z*chartB A z (fderiv ℝ J y aᵢ) (fderiv ℝ J y aⱼ) := pair z _ _
    _=c z*gSharp x (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aᵢ)
        (mfderiv NativeSpaceModel STModel (κ∘k.symm) y aⱼ) := congrArg (fun h=>c z*h) AJ
    _=_ := by
      have axis (i : SpaceModel) :
          (mfderiv NativeSpaceModel STModel (κ∘k.symm) y : SpaceModel→L[ℝ]TVec x) i=S (L i) :=
        congrArg (fun F : SpaceModel→L[ℝ]TVec x=>F i) composed
      have LHS := congrArg₂ (fun a b : ℝ=>a*b) scale.symm
        (congrArg₂ (fun a b : TVec x=>gSharp x a b) (axis aᵢ) (axis aⱼ))
      have RHS := congrArg₂ (fun a b : TVec x=>g x a b) (axis aᵢ).symm (axis aⱼ).symm
      exact LHS.trans (rel.symm.trans RHS)

#print axioms the_genuine_signed_canonical_sharp_field_and_the_same_positive_finite_section_write_the_actual_M177_Gauss_Gram_with_no_ambient_tensor_identification
end
end EMClassification.Tod3.C30RSeatFlux
