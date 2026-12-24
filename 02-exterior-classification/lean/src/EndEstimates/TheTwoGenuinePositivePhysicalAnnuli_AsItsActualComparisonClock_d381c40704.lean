import C30RSeatSpin.OriginalPhysicalTheSameRetainedFilledContactSequenceSelectsOneActualNativeReferenceHeightWithUniformPositiveComparisonPressure
import C30RSeatSpin.OriginalPhysicalTheSameTrueFiniteMeridianAndItsNormalizedRoofHaveIdenticalRawFourCoordinates
import C30RSeatSpin.OriginalPhysicalTheRetainedNativeComparisonSphereReadsItsSamePhysicalBaseNormalAndLapseR2
import C30RSeatSpin.OriginalPhysicalTheActualFiniteMeridianMeasurementPaysTheExactRetainedNativeComparisonLapseOfItsSameGraph
import C30RSeatSpin.OriginalPhysicalTheActualCorotatingMeridianMeasuresTheVerySameOriginalPositiveMarkedSphereWithoutAnAngularSurjectivityInput
import C30RSeatSpin.OriginalPhysicalActualSolvedCofinalFamiliesForceOneLateCutoffForEveryExistingPositiveParameterRootR2
import C30RTod6OneActualPositiveSharpFillingHasOneCanonicalHeightOnItsEntireRetainedCorotatingAnnulusForAllRadiiAndNotSeparateLocalGraphChoices

/-! Physical same-root bridge across the two actual open annuli. The native comparison clock and the material root keep distinct declaration names but exactly the same actual orbit chart. The source and native proof are self-contained relative to the original checked geometric parents, without any supposition that different physical normals agree. -/

/-! The open graph identity in the native continuation atlas is
produced by the exact original meridian, its retained source chart
and its genuine smooth finite roof. The coordinate derivatives are
taken on an original open positive germ; no inverse of the spatial
graph restriction is fitted, and no new section is chosen. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R" => (ℝ×Ω)

private theorem c30rTod6_positiveAnnularClockNativeLemma1
    (ε κ : ℝ) (y : Ω) (h : V→ℝ) (a : R)
    (hd : DifferentiableAt ℝ h (c30rTod6TrueNormalizedPositiveMeridianLinear ε (a-(0,y)))) :
    let C := fun b : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (b-(0,y))
    let t := fun b : R=>κ*h (C b)
    let g := fun b : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime t b,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace t b))
    DifferentiableAt ℝ C a ∧ DifferentiableAt ℝ g a := by
  intro C t g
  let L := c30rTod6TrueNormalizedPositiveMeridianLinear ε
  have dc : DifferentiableAt ℝ C a := L.differentiableAt.comp a (differentiableAt_id.sub_const (0,y))
  have td : DifferentiableAt ℝ t a := (hd.comp a dc).const_mul κ
  have d₀ : DifferentiableAt ℝ (c30rTod6MovingTrueRindlerTime t) a :=
    differentiableAt_fst.mul ((Real.hasDerivAt_sinh (t a)).differentiableAt.comp a td)
  have d₁ : DifferentiableAt ℝ (c30rTod6MovingTrueRindlerSpace t) a :=
    (differentiableAt_fst.mul ((Real.hasDerivAt_cosh (t a)).differentiableAt.comp a td)).prodMk differentiableAt_snd
  have P : Differentiable ℝ c30rTod6ActualRegularAngularPoint := by
    intro v
    unfold c30rTod6ActualRegularAngularPoint
    exact ((differentiableAt_fst.smul_const (endUnitAxis 0)).add
      ((differentiableAt_fst.comp v differentiableAt_snd).smul_const (endUnitAxis 1))).add
      ((differentiableAt_snd.comp v differentiableAt_snd).smul_const (endUnitAxis 2))
  exact ⟨dc,actualAxisRepack.symm.differentiableAt.comp a (d₀.prodMk ((P _).comp a d₁))⟩

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace E M] [ChartedSpace V S] [ChartedSpace V B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6TwoAnnuliCompatibleChart0 : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance c30rTod6TwoAnnuliCompatibleManifold0 : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

private theorem c30rTod6_positiveAnnularClockNativeLemma2
    (D : RestActualOriginalPhysicalEndReceipt H τ) (A : ActualSpatialMetricAtlas B)
    (P : OpenPartialHomeomorph Q B) (u : B→ℝ) (p : Q) (pP : p∈P.source)
    (read : ∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q)
    (X : E→M) (ε μ ν κ : ℝ) (ep : 0<ε) (kp : 0<κ) (y : Ω) (h : V→ℝ)
    (b : V×ℝ→Q) (O : Set V) (Oo : IsOpen O) (a : R) :
    let C := fun d : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (d-(0,y))
    let t := fun d : R=>κ*h (C d)
    let g := fun d : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime t d,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace t d))
    let v := fun d : R=>b (C d,h (C d))
    let q := (extChartAt CutModel p)∘v
    let j := actualGraphTiltedRepackImmersion (u∘(A.chart (P p)).symm)
    C a∈O → v a=p →
    ContDiffAt ℝ 1 h (C a) →
    ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel 1 b (C a,h (C a)) →
    (∀ x∈O,let q₀:=b (x,h x);
      (D.product (u (P q₀),q₀)).val=X (c30rTod5LiftArmScreen y+ε •
        actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h x,x)))) →
    ∃ W : Set R,IsOpen W ∧ a∈W ∧ DifferentiableAt ℝ g a ∧ DifferentiableAt ℝ q a ∧
      q a=A.chart (P p) (P p) ∧
      EqOn (X∘c30rTod6PhysicalNullRelabel μ ν∘g) (c30rSourceRoom D p∘j∘q) W := by
  intro C t g v q j aO ap dh db events
  obtain ⟨cD,gD⟩ := c30rTod6_positiveAnnularClockNativeLemma1 ε κ y h a (dh.differentiableAt (by norm_num))
  have cC : ContDiffAt ℝ 1 C a := by
    let L := c30rTod6TrueNormalizedPositiveMeridianLinear ε
    change ContDiffAt ℝ 1 (L∘fun d : R=>d-(0,y)) a
    exact L.contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const)
  have pv : ContDiffAt ℝ 1 (fun d:R=>(C d,h (C d))) a := cC.prodMk (dh.comp a cC)
  have vc : ContMDiffAt 𝓘(ℝ,R) CutModel 1 v a :=
    db.comp a (contMDiffAt_iff_contDiffAt.mpr pv)
  let E₀ := extChartAt CutModel p
  have ea : v a∈E₀.source := ap.symm ▸ mem_extChartAt_source p
  have pva : v a∈P.source := ap.symm ▸ pP
  have cf : ContMDiffAt CutModel 𝓘(ℝ,V) 1 E₀ (v a) :=
    contMDiffAt_extChartAt' (by simpa only [E₀,extChartAt_source] using ea)
  have qm : ContMDiffAt 𝓘(ℝ,R) 𝓘(ℝ,V) 1 q a := cf.comp a vc
  have qD : DifferentiableAt ℝ q a := (contMDiffAt_iff_contDiffAt.mp qm).differentiableAt (by norm_num)
  have Cw : C ⁻¹' O∈𝓝 a := cD.continuousAt.preimage_mem_nhds (Oo.mem_nhds aO)
  have vW : v ⁻¹' (P.source∩E₀.source)∈𝓝 a :=
    vc.continuousAt.preimage_mem_nhds ((P.open_source.inter (isOpen_extChartAt_source p)).mem_nhds ⟨pva,ea⟩)
  obtain ⟨W,sub,Wo,aW⟩ := mem_nhds_iff.mp (inter_mem Cw vW)
  have center : q a=A.chart (P p) (P p) := by
    change E₀ (v a)=_
    rw [ap]
    exact (read p pP (mem_extChartAt_source p)).2.symm
  refine ⟨W,Wo,aW,gD,qD,center,?_⟩
  intro d dW
  have hc : C d∈O := (sub dW).1
  have vp : v d∈P.source := (sub dW).2.1
  have ve : v d∈E₀.source := (sub dW).2.2
  obtain ⟨chart,coord⟩ := read (v d) vp ve
  have value : (u∘(A.chart (P p)).symm) (q d)=u (P (v d)) := by
    change u ((A.chart (P p)).symm (E₀ (v d)))=_
    rw [←coord,(A.chart (P p)).left_inv chart]
  have same : c30rSourceRoom D p (j (q d))=(D.product (u (P (v d)),v d)).val := by
    change (D.product ((actualAxisRepack (actualAxisRepack.symm
      ((u∘(A.chart (P p)).symm) (q d),q d))).1,
      E₀.symm (actualAxisRepack (actualAxisRepack.symm
      ((u∘(A.chart (P p)).symm) (q d),q d))).2)).val=_
    rw [ContinuousLinearEquiv.apply_symm_apply,value,show q d=E₀ (v d) by rfl,E₀.left_inv ve]
  have raw := c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates ε μ ν κ ep kp y h d
  change X (c30rTod6PhysicalNullRelabel μ ν (g d))=c30rSourceRoom D p (j (q d))
  rw [raw,same]
  exact (events (C d) hc).symm

end
end EMClassification.Tod4


/-! Direct use of the actual finite-root quantity in continuation.
The true original material measurement, not a separately supplied
coordinate bound, becomes the exact native lapse on the same
angular mark and the same retained graph. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R" => (ℝ×Ω)

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace E M] [ChartedSpace V S] [ChartedSpace V B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6TwoAnnuliCompatibleChart1 : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance c30rTod6TwoAnnuliCompatibleManifold1 : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

private theorem c30rTod6_positiveAnnularClockNativeLemma3
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q B) (u : B→ℝ) (p : Q) (pP : p∈P.source)
    (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (ad : (F.nativeSharp s).pressureAdmissible 0 u)
    (uc : ContDiffOn ℝ 2 (u∘(A.chart (P p)).symm) (A.chart (P p)).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1)
    (read : ∀ q∈P.source,q∈(extChartAt CutModel p).source→
       P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
       ∀ t : ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
         c30rGSharpFromOriginal D Qe p s (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (X : E→M) (ε μ ν κ : ℝ) (ep : 0<ε) (kp : 0<κ) (y : Ω) (h : V→ℝ)
    (b : V×ℝ→Q) (O : Set V) (Oo : IsOpen O) (a : R) (η : ℝ) :
    let C := fun d : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (d-(0,y))
    let x := C a
    let J := fun v : V=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ
      (actualAxisRepack.symm (h v,v))
    C a∈O → b (x,h x)=p →
    ContDiffAt ℝ 1 h x → ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel 1 b (x,h x) →
    (∀ v∈O,let q:=b (v,h v); (D.product (u (P q),q)).val=X (J v)) →
    MDifferentiableAt STModel STModel X (J x) →
    c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y s h x η →
    |(c30rTod2OriginalStationaryComparisonL D Qe s (P.symm (P p)))^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) (u∘(A.chart (P p)).symm))|<η := by
  intro C x J ax mark hs bs events Xs measured
  let t := fun d : R=>κ*h (C d)
  let g := fun d : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime t d,
    c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace t d))
  let J₀ := c30rTod6PhysicalNullRelabel μ ν
  let q := (extChartAt CutModel p)∘fun d : R=>b (C d,h (C d))
  let j := actualGraphTiltedRepackImmersion (u∘(A.chart (P p)).symm)
  obtain ⟨W,Wo,aW,gc,qc,center,eq⟩ :=
    c30rTod6_positiveAnnularClockNativeLemma2
      D A P u p pP (fun q h t=>⟨(read q h t).1,(read q h t).2.1⟩)
      X ε μ ν κ ep kp y h b O Oo a ax mark hs bs events
  have xcoord : J₀ (g a)=J x :=
    c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates ε μ ν κ ep kp y h a
  have XD : MDifferentiableAt STModel STModel X (J₀ (g a)) := xcoord.symm ▸ Xs
  have price :
      let m := X (J₀ (g a))
      let d := (mfderiv STModel STModel X (J₀ (g a))).comp J₀
      ∀ n : TVec m,c30rGlobalBaseTensor Qe s m n n= -1 →
        (∀ v : R,c30rGlobalBaseTensor Qe s m n (d (fderiv ℝ g a v))=0) →
        |-c30rGlobalBaseTensor Qe s m n (H.T m)|<η := by
    have loc : (ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))=a :=
      c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions ε ep y a
    change (let a' := (ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))
      let m := X (J₀ (g a'))
      let d := (mfderiv STModel STModel X (J₀ (g a'))).comp J₀
      ∀ n : TVec m,c30rGlobalBaseTensor Qe s m n n= -1 →
        (∀ v : R,c30rGlobalBaseTensor Qe s m n (d (fderiv ℝ g a' v))=0) →
        |-c30rGlobalBaseTensor Qe s m n (H.T m)|<η) at measured
    rw [loc] at measured
    exact measured
  have ec : A.chart (P p) (P p)=(extChartAt CutModel p) p :=
    (read p pP (mem_extChartAt_source p)).2.1
  have metric : (F.nativeSharp s).metricAt 0 (P p) (j (A.chart (P p) (P p)))=
    c30rGSharpFromOriginal D Qe p s (j (A.chart (P p) (P p))) := by
    change (F.nativeSharp s).metricAt 0 (P p)
      (actualAxisRepack.symm ((u∘(A.chart (P p)).symm) (A.chart (P p) (P p)),A.chart (P p) (P p)))=
      c30rGSharpFromOriginal D Qe p s
      (actualAxisRepack.symm ((u∘(A.chart (P p)).symm) (A.chart (P p) (P p)),A.chart (P p) (P p)))
    exact ec.symm ▸ (read p pP (mem_extChartAt_source p)).2.2
      ((u∘(A.chart (P p)).symm) (A.chart (P p) (P p)))
  exact c30rTod2_the_true_positive_meridian_base_normal_test_is_exactly_the_small_original_native_comparison_lapse_of_that_retained_graph
    D Qe A F P p pP s ss u ad uc raw X J₀ g q W Wo a aW XD gc qc η ec metric center eq price

end
end EMClassification.Tod4


/-! Direct use of the actual finite-root quantity in continuation.
The true original material measurement, not a separately supplied
coordinate bound, becomes the exact native lapse on the same
angular mark and the same retained graph. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R" => (ℝ×Ω)

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace E M] [ChartedSpace V S] [ChartedSpace V B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6TwoAnnuliCompatibleChart2 : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance c30rTod6TwoAnnuliCompatibleManifold2 : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

private theorem c30rTod6_positiveAnnularClockNativeLemma4
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q B) (u : B→ℝ) (p : Q) (pP : p∈P.source)
    (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (ad : (F.nativeSharp s).pressureAdmissible 0 u)
    (uc : ContDiffOn ℝ 2 (u∘(A.chart (P p)).symm) (A.chart (P p)).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1)
    (read : ∀ q∈P.source,q∈(extChartAt CutModel p).source→
       P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
       ∀ t : ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
         c30rGSharpFromOriginal D Qe p s (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (X : E→M) (ε μ ν κ : ℝ) (ep : 0<ε) (kp : 0<κ) (y : Ω) (h : V→ℝ)
    (b : V×ℝ→Q) (O : Set V) (Oo : IsOpen O) (a : R) (η : ℝ) :
    let C := fun d : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (d-(0,y))
    let x := C a
    let J := fun v : V=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ
      (actualAxisRepack.symm (h v,v))
    C a∈O → b (x,h x)=p →
    ContDiffAt ℝ 1 h x → ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel 1 b (x,h x) →
    (∀ v∈O,let q:=b (v,h v); (D.product (u (P q),q)).val=X (J v)) →
    c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y s h x η →
    |(c30rTod2OriginalStationaryComparisonL D Qe s (P.symm (P p)))^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) (u∘(A.chart (P p)).symm))|<η := by
  intro C x J ax mark hs bs events measured
  by_cases XD : MDifferentiableAt STModel STModel X (J x)
  · exact c30rTod6_positiveAnnularClockNativeLemma3
      D Qe A F P u p pP s ss ad uc raw read X ε μ ν κ ep kp y h b O Oo a η ax mark hs bs events XD measured
  let w := u∘(A.chart (P p)).symm
  let j := actualGraphTiltedRepackImmersion w
  let y₀ := A.chart (P p) (P p)
  let z := j y₀
  let G := (F.nativeSharp s).metricAt 0 (P p)
  let m := c30rSourceRoom D p z
  let n : E := (c30rGlobalL Qe s m)^(-(1/3):ℝ) •
    (mfderiv STModel STModel (c30rSourceRoom D p) z)
      (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u (P p)) z)
  have ec : y₀=(extChartAt CutModel p) p := (read p pP (mem_extChartAt_source p)).2.1
  have metric : G z=c30rGSharpFromOriginal D Qe p s z := by
    have E₀ := (read p pP (mem_extChartAt_source p)).2.2 (w y₀)
    change (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (w y₀,y₀))=
      c30rGSharpFromOriginal D Qe p s (actualAxisRepack.symm (w y₀,y₀))
    rwa [←ec] at E₀
  obtain ⟨event,_,_,unit,_,lapse,_⟩ :=
    c30rTod2_the_same_retained_native_comparison_height_pays_its_exact_base_normal_and_physical_Killing_lapse_from_its_own_centered_pressure
      D Qe A F P p pP s ss u ad uc raw ec metric
  have same : m=X (J x) := by
    change m=(D.product (u (P p),p)).val at event
    have hz := events x ax
    change (D.product (u (P (b (x,h x))),b (x,h x))).val=X (J x) at hz
    rw [mark] at hz
    exact event.trans hz
  let t := fun d : R=>κ*h (C d)
  let g := fun d : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime t d,
    c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace t d))
  let J₀ := c30rTod6PhysicalNullRelabel μ ν
  have loc : (ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))=a :=
    c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions ε ep y a
  have rawAt : J₀ (g a)=J x :=
    c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates ε μ ν κ ep kp y h a
  change (let a' := (ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))
    let m' := X (J₀ (g a'))
    let d := (mfderiv STModel STModel X (J₀ (g a'))).comp J₀
    ∀ n' : TVec m',c30rGlobalBaseTensor Qe s m' n' n'= -1 →
      (∀ v : R,c30rGlobalBaseTensor Qe s m' n' (d (fderiv ℝ g a' v))=0) →
      |-c30rGlobalBaseTensor Qe s m' n' (H.T m')|<η) at measured
  rw [loc] at measured
  let Pt := fun u₀ : E=>
    let m' := X u₀
    let d := (mfderiv STModel STModel X u₀).comp J₀
    ∀ n' : TVec m',c30rGlobalBaseTensor Qe s m' n' n'= -1 →
      (∀ v : R,c30rGlobalBaseTensor Qe s m' n' (d (fderiv ℝ g a v))=0) →
      |-c30rGlobalBaseTensor Qe s m' n' (H.T m')|<η
  have tested : Pt (J x) := Eq.mp (congrArg Pt rawAt) (show Pt (J₀ (g a)) from measured)
  have und : c30rGlobalBaseTensor Qe s (X (J x)) n n= -1 := by
    rw [←same]
    exact unit
  have pair : |-c30rGlobalBaseTensor Qe s (X (J x)) n (H.T (X (J x)))|<η := by
    apply tested n und
    intro v
    rw [mfderiv_zero_of_not_mdifferentiableAt XD]
    change (c30rGlobalBaseTensor Qe s (X (J x)) n) 0=0
    exact map_zero _
  have price : |-c30rGlobalBaseTensor Qe s m n (H.T m)|<η := by
    rw [same]
    exact pair
  change -c30rGlobalBaseTensor Qe s m n (H.T m)=_ at lapse
  rwa [lapse] at price

end
end EMClassification.Tod4


/-! The actual true finite physical measurement covers the material
angular mark, whereas the retained continuation frontier is indexed
by the original orbit mark. The same original flight and the actual
positive copy of the SAME truncated core remove that last difference.
The conclusion is simultaneous at all original marks, without another
cover, chosen section, chart, normal or angular surjectivity input. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Metric ContinuousLinearMap TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

variable {M S B Y I : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace V S] [ChartedSpace V B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6TwoAnnuliCompatibleChart3 : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance c30rTod6TwoAnnuliCompatibleManifold3 : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

private theorem c30rTod6_positiveAnnularClockNativeLemma5
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q B) (u : B→ℝ) (K : Set Q) (incl : K→B)
    (r : ℝ) (rr : r∈Icc (0:ℝ) 1) (ad : (F.nativeSharp r).pressureAdmissible 0 u)
    (uc : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1)
    (register : ∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ t : ℝ,(F.nativeSharp r).metricAt 0 (P p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Qe p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (copy : ∀ q∈P.source,∃ hit:q∈K,P q=incl ⟨q,hit⟩)
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (act : StationaryFlow Y)
    (k : I→OpenPartialHomeomorph Y Ω) (X : I→E→M)
    (ε : I→ℝ) (ctr : I→Ω) (s₀ b₀ : I→ℝ) (J₀ : Finset I)
    (U : I→Opens V) (h : I→V→ℝ)
    (σ μ ν κ d η : ℝ) (sg : σ^2=1) (kp : 0<κ)
    (root : ∀ i∈J₀,0<ε i)
    (cover : ∀ y:Y,∃ i∈J₀,y∈(k i).source ∧ (r,(k i) y)∈closedBall (s₀ i,ctr i) (b₀ i)) :
    let q := fun i (v:V×ℝ)=>e.symm (-Real.log (ε i*v.1 0),
      act.eval (-v.2) ((k i).symm (ctr i + ε i • (v.1 1,v.1 2))))
    let Pos : Set V:=ball (0:V) 1∩{z|0<z 0}
    (∀ i∈J₀,∀ v∈U i,∀ t:ℝ,q i (v,t)∈P.source ∧
      ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ (q i) (v,t)) →
    (∀ i∈J₀,ContDiffOn ℝ ∞ (h i) (U i)) →
    (∀ i∈J₀,∀ v∈U i,∀ t:ℝ,(∃ hit:q i (v,t)∈K,σ*t=u (incl ⟨q i (v,t),hit⟩))↔t=h i v) →
    (∀ i∈J₀,∀ v∈Pos,v∈U i→∃ hit:q i (v,h i v)∈K,
      (D.product (u (incl ⟨q i (v,h i v),hit⟩),q i (v,h i v))).val=
      X i (c30rTod5LiftArmScreen (ctr i)+ε i • actualTwoRatioRindlerShape μ ν κ
        (actualAxisRepack.symm (h i v,v)))) →
    (∀ i∈J₀,∀ x:V,(r,((ctr i).1+ε i*x 1,(ctr i).2+ε i*x 2))∈closedBall (s₀ i,ctr i) (b₀ i)→
      ε i*x 0=Real.exp (-d)→x∈Pos ∧ x∈U i ∧
      c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse
        Qe (X i) μ ν κ (ε i) (ctr i) r (h i) x η) →
    ∀ w : Y,let p:=e.symm (d,w);
      p∈P.source ∧
      |(c30rTod2OriginalStationaryComparisonL D Qe r (P.symm (P p)))^(1/3:ℝ)/
         Real.sqrt (actualFillingCenteredNativePressure A (F.nativeSharp r) 0 (P p) (u∘(A.chart (P p)).symm))|<η := by
  intro q Pos fields smooth fiber geom bound w p
  let t := u (P p)/σ
  let aw := act.eval t w
  obtain ⟨i,iJ,ai,near⟩ := cover aw
  let a := (Real.exp (-d),k i aw)
  let x := c30rTod6TrueNormalizedPositiveMeridianLinear (ε i) (a-(0,ctr i))
  have vals := c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions
    (ε i) (root i iJ) (ctr i) a
  have xr : ε i*x 0=Real.exp (-d) := congrArg Prod.fst vals
  have ya : ((ctr i).1+ε i*x 1,(ctr i).2+ε i*x 2)=k i aw := congrArg Prod.snd vals
  obtain ⟨xp,xU,price⟩ := bound i iJ x (by rwa [ya]) xr
  have σz : σ≠0 := by intro z; rw [z] at sg; norm_num at sg
  have sameFiber (v : V) (vU : v∈U i) (z : ℝ) :
      σ*z=u (P (q i (v,z))) ↔ z=h i v := by
    obtain ⟨hit,eP⟩ := copy (q i (v,z)) (fields i iJ v vU z).1
    constructor
    · intro eq
      apply (fiber i iJ v vU z).mp
      exact ⟨hit,(by rwa [←eP])⟩
    · intro rootH
      obtain ⟨hit',eq⟩ := (fiber i iJ v vU z).mpr rootH
      rw [eP]
      exact eq
  obtain ⟨_,_,_,site⟩ :=
    c30rTod2_the_same_actual_roof_measures_every_original_marked_angle_by_its_own_physical_corotation_and_recovers_the_original_cut_point
      e (k i) act P u (h i) σ (ε i) d σz (root i iJ) (ctr i) w ai (sameFiber x xU)
  have sp : q i (x,h i x)=p := site
  have pP : p∈P.source := sp ▸ (fields i iJ x xU (h i x)).1
  let O := Pos∩(U i:Set V)
  have rc : Continuous (fun v:V=>v 0) := (EuclideanSpace.proj (0:Ix3) : V→L[ℝ]ℝ).continuous
  have Oo : IsOpen O := (Metric.isOpen_ball.inter (isOpen_lt continuous_const rc)).inter (U i).isOpen
  have hh : ContDiffAt ℝ 1 (h i) x :=
    ((smooth i iJ).contDiffAt ((U i).isOpen.mem_nhds xU)).of_le (by simp)
  have qb : ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel 1 (q i) (x,h i x) :=
    ((fields i iJ x xU (h i x)).2).of_le (by simp)
  have event (v : V) (vO : v∈O) :
      (D.product (u (P (q i (v,h i v))),q i (v,h i v))).val=
        X i (c30rTod5LiftArmScreen (ctr i)+ε i • actualTwoRatioRindlerShape μ ν κ
          (actualAxisRepack.symm (h i v,v))) := by
    obtain ⟨hit,obs⟩ := geom i iJ v vO.1 vO.2
    obtain ⟨hit',pr⟩ := copy (q i (v,h i v)) (fields i iJ v vO.2 (h i v)).1
    rw [pr]
    exact obs
  exact ⟨pP,c30rTod6_positiveAnnularClockNativeLemma4
    D Qe A F P u p pP r rr ad (uc (P p)) raw (register p pP) (X i)
    (ε i) μ ν κ (root i iJ) kp (ctr i) (h i) (q i) O Oo a η ⟨xp,xU⟩ sp hh qb event price⟩

end
end EMClassification.Tod4


/-! The physical measuring annulus and the native registering
annulus can use different auxiliary fixed depths. At the very
same positive sphere below both caps their intersection contains
the same literal roof (not a second solution). The late cutoff is
then quantified over every already existing compact native root,
without assuming existence at new parameters. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Metric ContinuousLinearMap TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

private theorem c30rTod6_positiveAnnularClockNativeLemma6
    {Y : Type*} [TopologicalSpace Y] (k : OpenPartialHomeomorph Y Ω)
    (y : Ω) (ε b lo lo' d : ℝ) (x : V)
    (has : x∈c30rTod6EntireOriginalMovingAnnulus k y ε b lo)
    (rad : ε*x 0=Real.exp (-d)) (deep : lo'<d) :
    x∈c30rTod6EntireOriginalMovingAnnulus k y ε b lo' := by
  have cap : Real.exp (-d)<Real.exp (-lo') := Real.exp_lt_exp.mpr (neg_lt_neg deep)
  have p : ε*x 0<Real.exp (-lo') := by rwa [rad]
  exact ⟨⟨has.1.1,p⟩,has.2⟩

variable {M S Y I : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace V S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6TwoAnnuliCompatibleChart4 : ChartedSpace V Q := H.actualOrbitChartedSpace
local instance c30rTod6TwoAnnuliCompatibleManifold4 : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

theorem c30rTod6_the_two_open_positive_annuli_of_the_same_true_physical_surface_control_every_late_native_lapse_in_the_actual_shrinking_clock_family
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (B : ℕ→Type*) [∀ n,TopologicalSpace (B n)] [∀ n,ChartedSpace V (B n)] [∀ n,IsManifold CutModel ∞ (B n)]
    (A : ∀ n,ActualSpatialMetricAtlas (B n)) (F : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (P : ∀ n,OpenPartialHomeomorph Q (B n)) (K : ℕ→Set Q) (incl : ∀ n,K n→B n)
    (Roots : ℕ→Type*) (seed : ∀ n,Roots n)
    (s : ∀ n,Roots n→ℝ) (steps : ∀ n r,s n r∈Icc (0:ℝ) 1)
    (u : ∀ n,Roots n→B n→ℝ)
    (ad : ∀ n r,((F n).nativeSharp (s n r)).pressureAdmissible 0 (u n r))
    (uc : ∀ n r p,ContDiffOn ℝ 2 (u n r∘((A n).chart p).symm) ((A n).chart p).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1)
    (copy : ∀ n q,q∈(P n).source→∃ hit:q∈K n,P n q=incl n ⟨q,hit⟩)
    (reg : ∀ n r,∀ p∈(P n).source,∀ q∈(P n).source,q∈(extChartAt CutModel p).source→
      P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
      ∀ t : ℝ,((F n).nativeSharp (s n r)).metricAt 0 (P n p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Qe p (s n r) (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (act : StationaryFlow Y)
    (k : I→OpenPartialHomeomorph Y Ω) (X : I→E→M)
    (ε : I→ℝ) (ctr : I→Ω) (s₀ b₀ : I→ℝ) (J₀ : Finset I)
    (bb : ℕ→ℝ) (lo lo' σ μ ν κ d η : ℝ) (sg : σ^2=1) (kp : 0<κ) (depth : lo'<d)
    (hi : ∀ i∈J₀,0<ε i)
    (cover : ∀ r∈Icc (0:ℝ) 1,∀ y:Y,∃ i∈J₀,y∈(k i).source ∧ (r,(k i) y)∈closedBall (s₀ i,ctr i) (b₀ i))
    (h : ∀ i n,Roots n→V→ℝ) :
    let q := fun i (v:V×ℝ)=>e.symm (-Real.log (ε i*v.1 0),
      act.eval (-v.2) ((k i).symm (ctr i+ε i • (v.1 1,v.1 2))))
    let Pos : Set V := ball (0:V) 1∩{z|0<z 0}
    let U := fun i n=>c30rTod6EntireOriginalMovingAnnulus (k i) (ctr i) (ε i) (bb n) lo
    let U' := fun i n=>c30rTod6EntireOriginalMovingAnnulus (k i) (ctr i) (ε i) (bb n) lo'
    (∀ n,∀ i∈J₀,∀ v∈U' i n,∀ t:ℝ,q i (v,t)∈(P n).source ∧
      ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ (q i) (v,t)) →
    (∀ f : ∀ n,Roots n,
      (∀ n,∀ i∈J₀,ContDiffOn ℝ ∞ (h i n (f n)) (U i n)) ∧
      (∀ n,∀ i∈J₀,∀ v∈U i n,∀ t:ℝ,(∃ hit:q i (v,t)∈K n,
        σ*t=u n (f n) (incl n ⟨q i (v,t),hit⟩))↔t=h i n (f n) v) ∧
      (∀ n,∀ i∈J₀,∀ v∈Pos,v∈U i n→
        ∃ hit:q i (v,h i n (f n) v)∈K n,
        (D.product (u n (f n) (incl n ⟨q i (v,h i n (f n) v),hit⟩),q i (v,h i n (f n) v))).val=
        X i (c30rTod5LiftArmScreen (ctr i)+ε i • actualTwoRatioRindlerShape μ ν κ
          (actualAxisRepack.symm (h i n (f n) v,v)))) ∧
      ∀ᶠ n in atTop,∀ i∈J₀,∀ x:V,
        (s n (f n),((ctr i).1+ε i*x 1,(ctr i).2+ε i*x 2))∈closedBall (s₀ i,ctr i) (b₀ i)→
        ε i*x 0=Real.exp (-d)→x∈Pos ∧ x∈U i n ∧
        c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse
          Qe (X i) μ ν κ (ε i) (ctr i) (s n (f n)) (h i n (f n)) x η) →
    ∃ N : ℕ,∀ n≥N,∀ r : Roots n,∀ w : Y,let p:=e.symm (d,w);
      p∈(P n).source ∧
      |(c30rTod2OriginalStationaryComparisonL D Qe (s n r) ((P n).symm (P n p)))^(1/3:ℝ)/
         Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n r)) 0 (P n p)
            (u n r∘((A n).chart (P n p)).symm))|<η := by
  intro q Pos U U' field all
  let paid (n : ℕ) (r : Roots n) := ∀ w : Y,let p:=e.symm (d,w);
    p∈(P n).source ∧
    |(c30rTod2OriginalStationaryComparisonL D Qe (s n r) ((P n).symm (P n p)))^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n r)) 0 (P n p)
           (u n r∘((A n).chart (P n p)).symm))|<η
  have every (f : ∀ n,Roots n) : ∀ᶠ n in atTop,paid n (f n) := by
    obtain ⟨smooth,law,geom,bound⟩ := all f
    filter_upwards [bound] with n bnd
    let W := fun i=>U i n⊓U' i n
    exact c30rTod6_positiveAnnularClockNativeLemma5
      D Qe (A n) (F n) (P n) (u n (f n)) (K n) (incl n) (s n (f n)) (steps n (f n))
      (ad n (f n)) (uc n (f n)) raw (reg n (f n)) (copy n)
      e act k X ε ctr s₀ b₀ J₀ W (fun i=>h i n (f n)) σ μ ν κ d η sg kp hi (cover _ (steps n (f n)))
      (fun i ii x hx t=>field n i ii x hx.2 t) (fun i ii=>(smooth n i ii).mono (fun _ x=>x.1))
      (fun i ii x hx t=>law n i ii x hx.1 t) (fun i ii x xp xu=>geom n i ii x xp xu.1)
      (fun i ii x near rad=>by
        obtain ⟨xp,xu,rate⟩ := bnd i ii x near rad
        have xu' : x∈U' i n :=
          c30rTod6_positiveAnnularClockNativeLemma6
            (k i) (ctr i) (ε i) (bb n) lo lo' d x xu rad depth
        exact ⟨xp,⟨xu,xu'⟩,rate⟩)
  exact eventually_atTop.mp (c30rTod2_any_actual_family_of_existing_late_roots_detects_every_failure_of_one_uniform_cutoff Roots seed paid every)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod6_the_two_open_positive_annuli_of_the_same_true_physical_surface_control_every_late_native_lapse_in_the_actual_shrinking_clock_family
