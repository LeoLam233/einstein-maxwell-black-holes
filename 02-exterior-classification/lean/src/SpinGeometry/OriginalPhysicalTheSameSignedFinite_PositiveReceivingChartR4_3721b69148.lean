import C30RSeatSpin.OriginalPhysicalEachActualFiniteEndHasOneLiteralFiniteCoverOfItsOwnSignedInwardAngularRoomsR3
import C30RSeatSpin.OriginalPhysicalTheActualNonsingularPositiveSignedChartReadsEveryNativeInwardGaussRowWithoutExtraDifferentialR2

/-! One original finite signed chamber has its smooth scalar on both
sides. On its actual positive receiving chart, the four measured
forms give exactly the original Gauss currents and stationary row. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

def c30rTod2FiniteInwardAmbientGraphErnst
    (N:RestActualOriginalPhysicalEndReceipt H τ)(g:E→ChartBilinear)(t:E→E)
    (ea eb ψ:E→ℝ)(j:V→E)(y:V):ℂ:=
  let α:=N.a⁻¹
  knActualSmoothFiniteFaceUntransformedU α (-(α^2*g (j y) (t (j y)) (t (j y))))
    (ea (j y)) (eb (j y)) (ψ (j y))

set_option maxRecDepth 10000 in
theorem c30rTod2_the_same_actual_signed_finite_roof_writes_its_original_threshold_and_both_paired_fields_on_its_literal_positive_Gauss_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)
    (w:Q→ℝ)(ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))(c:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y)
    (σ:Q→H.actualOutsideOpen)(sec:∀q,H.actualOrbitProjection (σ q)=q)
    (k:OpenPartialHomeomorph Q V)(O:Set V)(oo:IsOpen O)(sub:O⊆R.spatial)
    (η:(m:M)→TVec m)(slot:Q→ActualPairSlot):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let κ:=fun q=>(σ q).val
    let F:=κ∘k.symm
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let W:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    let P:=O∩k.target
    let α:=N.a⁻¹
    let j:=actualStationaryGraphWrittenInclusion R.roof
    let G:=R.rawGram∘j
    let T:=fun z=>α • R.time (j z)
    let U:=c30rTod2FiniteInwardAmbientGraphErnst N R.rawGram R.time R.electric R.magnetic R.twist j
    let Er:=fun z=>1-2*U z
    let Phi:=fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge α (R.electric (j z)) (R.magnetic (j z))
    let raw:=fun z i=>R.rawForms i (j z)
    let C:=fun z i=>actualFiniteSignedPhaseAndADMCorrectedInputs (raw z) α θ (R.electric (j z)) (R.magnetic (j z)) i
    let J:=fderiv ℝ j
    let q:=fun z=>1+G z (T z) (T z)
    let d:=fun z=>Complex.normSq (U z)
    let lift:=fun z i=>knActualPhysicalClockFreeHorizontalFaceRank (G z) (T z) (J z (endUnitAxis i))
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    (∀z∈P,F z=R.writer (j z) ∧ j z∈R.positiveWedge ∧
      ContMDiffAt STModel STModel ∞ R.writer (j z) ∧
      mfderiv STModel STModel R.writer (j z) (R.time (j z))=H.T (R.writer (j z)) ∧
      ∀u v,G z u v=H.g (R.writer (j z)) (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v) ∧
        chartB R.parameterZero (j z) u v=c30rGlobalSharpTensor Qe 0 (R.writer (j z))
          (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v)) →
    (∀x,met (κ x) (η (κ x)) (η (κ x))= -1) →
    (∀x v,met (κ x) (η (κ x)) (mfderiv CutModel STModel κ x v)=0) →
    (∀x,(slot x).n=lapse x ∧ (slot x).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ x).re ∧ 0<lapse x) →
    ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ T O ∧ ContDiffOn ℝ ∞ J O ∧
    ContDiffOn ℝ ∞ (fun z=>((1-Er z)/2).re) O ∧ ContDiffOn ℝ ∞ (fun z=>((1-Er z)/2).im) O ∧
    (∀z∈O,0<q z ∧ 0<((1-Er z)/2).re ∧ G z (eAxis 0) (eAxis 0)<0 ∧ ∀u v,G z u v=G z v u) ∧
    ∃ (dt:V→E→L[ℝ]ℝ)(ν:V→E),
      let G₀:=fun z=>knActualOriginalSectionTransformedMetricCLM (G z) (T z) (dt z) (d z)
      ∀z∈P,
        actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (G z) (T z) (d z)) (fun i=>J z (endUnitAxis i))=
          restMassActualNativeSpatialSectionPull F met z ∧
        (dt z (T z)=1 ∧ ∀v,dt z (J z v)=0) ∧
        (G₀ z (ν z) (ν z)= -1 ∧ (∀v,G₀ z (ν z) (J z v)=0) ∧ 0< -(G₀ z (ν z) (T z))) ∧
        ((slot (k.symm z)).n= -(G₀ z (ν z) (T z)) ∧ (slot (k.symm z)).p= -(knActualReducedErnstValueAt (Er z)).re) ∧
        restMassActualNativeSpatialSectionPull F (fun z=>(W z).2) z=
          (fun i h=>trueFinitePairedElectricFormValue (U z) (Phi z) (q z) (C z) (lift z i) (lift z h)) ∧
        restMassActualNativeSpatialSectionPull F (fun z=>(W z).1) z=
          (fun i h=>∑ a:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients
            (U z) (Phi z) (q z) a*C z a (lift z i) (lift z h)) ∧
        (fun i:Ix3=>met (F z) (N.a⁻¹ • H.T (F z)) (mfderiv NativeSpaceModel STModel F z (endUnitAxis i)))=
          (fun i=>G z (T z) (J z (endUnitAxis i))/q z):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro κ F met W lapse P α j G T U Er Phi raw C J q d lift ss kb chart unit normal cards
  obtain ⟨Eo,_,gs,ts,_,_,_,_,safe,lor,_,Wo,_,roof,into,_,_,es,bs,ps,rs,
    denominators,ωs,βs,sh,alt,physical,_,_⟩:=R.actual
  have js₀:ContDiffOn ℝ ∞ j R.spatial:=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (roof.prodMk contDiff_id.contDiffOn)
  have js:ContDiffOn ℝ ∞ j O:=js₀.mono sub
  have useJ:MapsTo j O R.ambient:=fun _ hz=>into (sub hz)
  have bg:ContDiffOn ℝ ∞ G O:=gs.comp js useJ
  have tv:ContDiffOn ℝ ∞ (R.time∘j) O:=ts.comp js useJ
  have smT:ContDiffOn ℝ ∞ T O:=by
    change ContDiffOn ℝ ∞ (fun z:V=>α • (R.time∘j) z) O
    exact (contDiffOn_const (c:=α)).smul tv
  have smJ:ContDiffOn ℝ ∞ J O:=js.fderiv_of_isOpen oo (by simp)
  let f:=fun z=> -(α^2*G z (R.time (j z)) (R.time (j z)))
  have fs:ContDiffOn ℝ ∞ f O:=(contDiffOn_const.mul ((bg.clm_apply tv).clm_apply tv)).neg
  have aes:=es.comp js useJ
  have bbs:=bs.comp js useJ
  have ψps:=ps.comp js useJ
  have re:ContDiffOn ℝ ∞ (fun z=>(1-f z+(α*R.electric (j z))^2+(α*R.magnetic (j z))^2)/2) O:=
    (((contDiffOn_const.sub fs).add ((contDiffOn_const.mul aes).pow 2)).add ((contDiffOn_const.mul bbs).pow 2)).div_const 2
  have im:ContDiffOn ℝ ∞ (fun z=> -(α^2*R.twist (j z))/2) O:=((contDiffOn_const.mul ψps).neg).div_const 2
  have Us:ContDiffOn ℝ ∞ U O:=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn re).add (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn im))
  have equal(z:V):(1-Er z)/2=U z:=by
    change (1-(1-2*U z))/2=U z
    ring
  have eqU:(fun z=>(1-Er z)/2)=U:=funext equal
  have hit(z:V)(hz:z∈P):z∈R.spatial∩j⁻¹' R.positiveWedge:=⟨sub hz.1,(chart z hz).2.1⟩
  have slots(z:V)(hz:z∈P):Er z=knActualRawPhysicalMarkedErnst H N (R.writer (j z)):=by
    have u:U z=(1-knActualRawPhysicalMarkedErnst H N (R.writer (j z)))/2:=(physical z (hit z hz)).1
    change 1-2*U z=_
    rw [u]
    ring
  have good(z:V)(hz:z∈O):0<q z ∧ 0<((1-Er z)/2).re ∧ G z (eAxis 0) (eAxis 0)<0 ∧ ∀u v,G z u v=G z v u:=by
    have p:=denominators z (sub hz)
    rw [equal]
    exact ⟨(by norm_num:(0:ℝ)<1/2).trans p.1,(by norm_num:(0:ℝ)<1/4).trans p.2.1,(safe (j z) (useJ hz)).1,R.rawSymm (j z)⟩
  obtain ⟨D,_,ds⟩:=
    c30rTod2_the_original_positive_event_and_its_actual_sharp_nondegenerate_tensor_pay_every_native_inward_Gauss_read_on_the_same_receiving_chart
      H N σ sec k O oo R.writer j G T R.parameterZero (c30rGlobalSharpTensor Qe 0) C η θ Er Phi slot
      ss kb js (fun z hz=>(chart z hz).2.2.1) (fun z hz=>(chart z hz).1)
      (fun z hz=>⟨(lor (j z) (useJ hz.1)).2.1,fun u v=>((chart z hz).2.2.2.2 u v).2⟩)
      (fun z hz u v=>((chart z hz).2.2.2.2 u v).1)
      (fun z hz=>by
        change mfderiv STModel STModel R.writer (j z) (α • R.time (j z))=_
        rw [map_smul,(chart z hz).2.2.2.1])
      (fun z hz=>(physical z (hit z hz)).2.2)
      (fun z hz=>⟨slots z hz,(physical z (hit z hz)).2.1,by change (1-Er z)/2≠0; rw [equal z]; exact (denominators z (sub hz.1)).2.2,
        (good z hz.1).1.ne'⟩) unit normal cards
  let dt (z:V):E→L[ℝ]ℝ:=(mfderiv STModel RModel (actualRecoveryOriginalSectionClock H N σ) (F z)).comp (D z).toContinuousLinearMap
  let ν(z:V):E:=(D z).symm (η (F z))
  refine ⟨bg,smT,smJ,?_,?_,good,dt,ν,?_⟩
  · rw [show (fun z=>((1-Er z)/2).re)=Complex.reCLM∘U from congrArg (fun f:V→ℂ=>Complex.reCLM∘f) eqU]
    exact Complex.reCLM.contDiff.comp_contDiffOn Us
  · rw [show (fun z=>((1-Er z)/2).im)=Complex.imCLM∘U from congrArg (fun f:V→ℂ=>Complex.imCLM∘f) eqU]
    exact Complex.imCLM.contDiff.comp_contDiffOn Us
  intro G₀ z hz
  have bill:=ds z hz
  simp only [equal z] at bill
  exact bill

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_actual_signed_finite_roof_writes_its_original_threshold_and_both_paired_fields_on_its_literal_positive_Gauss_chart
