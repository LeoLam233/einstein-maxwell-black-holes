import C30RSeatSpin.OriginalPhysicalTheActuallySelectedFiniteCrossingChartPaysTheInwardSeedOfItsOwnMeasuredGaussDoubleR3
import C30RSeatSpin.OriginalPhysicalTheSameSignedSharpFieldAndItsActualRegularScaleWriteTheMeasuredFiniteGaussGramWithoutEquatingAmbientMetricsR4

/-! The two metric reflections and zero physical lapse belong to the
same signed chart of the final measured finite face. The physical
positive graph is not chosen again. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry SpinWeak SwitchedFlux
open Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "Rr" => actualFaceReflectLinear
variable {M S Y X I:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace Y][TopologicalSpace X][ChartedSpace V X]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 9500000 in
theorem c30rTod2_the_actual_finite_face_of_the_same_measured_final_section_retains_both_original_metric_reflections_and_its_true_zero_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)
    (normalized:N.a=1)(ae:N.electric=Qe.a)(be:N.magnetic=Qe.b)(te:N.twist=Qe.ψ)
    (gap:∀z∈H.outside,c30rOriginalF H z<1)
    (w:Q→ℝ)(ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))(c a:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y)
    {U:Set X}[Nonempty U](Cut:ActualPhysicalSphericalSeamNormalCover X I U)
    (π:U≃ₜQ)(ρ:X≃ₜX)(B:Set X)(J₀:B≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (ang:OpenPartialHomeomorph Y Ω)(K:ActualSpinMetricDoubleRoom X)
    (book:C30RTod2OneRegisteredAttachedFiniteCrossing N Qe θ w ch reg c a y R U Cut.originalOpen π ρ B J₀ ang K)
    (A:ActualSpatialMetricAtlas X)(p:X)(ip:I)(d:ℝ)(dp:0<d)(Achart:A.chart p=K.chart)(Agram:A.metric p=K.gram)
    (zero:A.chart p p 0=0)
    (cut:∀z∈(A.chart p).target,(A.chart p).symm z∈Cut.O ip ∧ Cut.t ip ((A.chart p).symm z)=d*z 0)
    (η:(m:M)→TVec m)(slot:Q→ActualPairSlot):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    let k₀:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen π (A.chart p)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=lapse q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re ∧ 0<lapse q) →
    actualGraphFaceMetricPull R.parameterZero=R.parameterZero ∧
    (∃ Gb:Cov2,(∀i j,ContDiffOn ℝ ∞ (fun z=>Gb z i j) R.ambient) ∧
      (∀z∈R.ambient,actualGraphFaceMetricPull Gb z=Gb z) ∧
      ∀z∈k₀.target,
        let j:=actualStationaryGraphWrittenInclusion R.roof
        (∀u v,chartB Gb (j z) u v=(c30rGlobalL Qe 0 (κ (k₀.symm z)))^(2/3:ℝ)*
          chartB R.parameterZero (j z) u v) ∧
        actualStationaryGraphWrittenMetric Gb R.roof z=A.metric p z) ∧
    ∃ (W:Set V)(n:V→ℝ),IsOpen W ∧ A.chart p p∈W ∧ W⊆(A.chart p).target ∧
      ContDiffOn ℝ ∞ n W ∧ n (A.chart p p)=0 ∧
      ∀z∈W∩k₀.target,n z=lapse (k₀.symm z):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met lapse k₀ sec ss unit normal slots
  let O:=(A.chart p).target
  let x:=A.chart p p
  let k:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen π (A.chart p)
  let F:=κ∘k.symm
  let j:=actualStationaryGraphWrittenInclusion R.roof
  let G:=R.rawGram∘j
  let T:=fun z=>N.a⁻¹ • R.time (j z)
  let J:=fderiv ℝ j
  let U₁:=c30rTod2FiniteInwardAmbientGraphErnst N R.rawGram R.time R.electric R.magnetic R.twist j
  let Er:=fun z=>1-2*U₁ z
  let Phi:=fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge N.a⁻¹ (R.electric (j z)) (R.magnetic (j z))
  let raw:=fun z i=>R.rawForms i (j z)
  have equal(z:V):(1-Er z)/2=U₁ z:=by change (1-(1-2*U₁ z))/2=U₁ z;ring
  have eqU:(fun z=>(1-Er z)/2)=U₁:=funext equal
  have oo:IsOpen O:=(A.chart p).open_target
  have xo:x∈O:=(A.chart p).map_source (A.memSource p)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,Kpos,kf,kb,Gg,sub,event⟩:=book
  have useO:O⊆R.spatial:=by change (A.chart p).target⊆_;rw [Achart];exact sub
  have forK:ContMDiffOn CutModel NativeSpaceModel ∞ k k.source:=by dsimp only [k];rw [Achart];exact kf
  have backK:ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target:=by dsimp only [k];rw [Achart];exact kb
  have data(z:V)(hz:z∈O∩k.target):
      F z=R.writer (j z) ∧ j z∈R.positiveWedge ∧ ContMDiffAt STModel STModel ∞ R.writer (j z) ∧
      mfderiv STModel STModel R.writer (j z) (R.time (j z))=H.T (R.writer (j z)) ∧
      ∀u v,G z u v=H.g (R.writer (j z)) (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v) ∧
      chartB R.parameterZero (j z) u v=c30rGlobalSharpTensor Qe 0 (R.writer (j z))
        (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v):=by
    have hz':z∈k.target:=hz.2
    dsimp only [F,k] at hz' ⊢
    rw [Achart] at hz' ⊢
    exact event z hz'
  obtain ⟨gs,ts,js,Erre,Erim,safe,dt,ν,fields⟩:=
    c30rTod2_the_same_actual_signed_finite_roof_writes_its_original_threshold_and_both_paired_fields_on_its_literal_positive_Gauss_chart
      N Qe θ w ch reg c y R σ sec k O oo useO η slot ss backK data unit normal slots
  obtain ⟨_,_,Bs,Ts,As,Tturn,Gturn,sharpTurn,time,_,_,Wo,_,hS,into,odd,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=R.actual
  have xflip:actualGraphFaceReflect x=x:=by
    apply PiLp.ext
    intro i
    rw [actualGraphFaceReflect_slot]
    by_cases zi:i=0
    · subst i
      change actualGraphFaceSign 0*x 0=x 0
      rw [show x 0=0 from zero,mul_zero]
    · simp [actualGraphFaceSign,zi]
  have roofZero:R.roof x=0:=by
    have hh:=odd x
    rw [xflip] at hh
    linarith only [hh]
  have j₀:j x 0=0:=roofZero
  have j₁:j x 1=0:=zero
  have jflip:Rr (j x)=j x:=by
    apply PiLp.ext
    intro i
    rw [actualFaceReflectLinear_slot]
    fin_cases i
    · change actualGraphFaceMetricSign 0*j x 0=j x 0; rw [j₀,mul_zero]
    · change actualGraphFaceMetricSign 1*j x 1=j x 1; rw [j₁,mul_zero]
    · exact one_mul _
    · exact one_mul _
  have hit:j x∈R.ambient:=into (useO xo)
  have timeEven:Rr (T x)=T x:=by
    have e:=Tturn (j x) hit
    rw [jflip] at e
    change Rr (N.a⁻¹ • R.time (j x))=N.a⁻¹ • R.time (j x)
    rw [map_smul,←e]
  have turn(u v:E):G x (Rr u) (Rr v)=G x u v:=by
    have e:=Gturn (j x) u v
    rw [jflip] at e
    exact e

  obtain ⟨bs,ts,js,ar,bi,good,dt,ν,fields⟩ := c30rTod2_the_same_actual_signed_finite_roof_writes_its_original_threshold_and_both_paired_fields_on_its_literal_positive_Gauss_chart
    N Qe θ w ch reg c y R σ sec k O oo useO η slot ss backK data unit normal slots
  have regRoof:DifferentiableAt ℝ R.roof x:=
    ((hS x (useO xo)).contDiffAt (Wo.mem_nhds (useO xo))).differentiableAt (by simp)
  have tSlots : T x 0=0 ∧ T x 1=0 := by
    constructor
    · have e := congrArg (fun v:E=>v 0) timeEven
      change (Rr (T x)) 0=T x 0 at e
      rw [actualFaceReflectLinear_slot,show actualGraphFaceMetricSign 0=(-1:ℝ) by rfl] at e
      linarith only [e]
    · have e := congrArg (fun v:E=>v 1) timeEven
      change (Rr (T x)) 1=T x 1 at e
      rw [actualFaceReflectLinear_slot,show actualGraphFaceMetricSign 1=(-1:ℝ) by rfl] at e
      linarith only [e]
  have kp:k.target⊆O:=fun _ hz=>hz.1
  have plusGram(z:V)(hz:z∈O∩k.target):
      actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (G z) (T z) (Complex.normSq ((1-Er z)/2)))
        (fun i=>J z (endUnitAxis i))=A.metric p z:=by
    have eqEr:(1-Er z)/2=U₁ z:=equal z
    have read := (fields z hz).1
    have y:z∈k.target:=hz.2
    dsimp only [k] at y
    rw [Achart] at y
    rw [Agram,eqEr,read]
    have e:restMassActualNativeSpatialSectionPull F met z=
        restMassActualNativeSpatialSectionPull
          (κ∘(actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen π K.chart).symm) met z:=by
      dsimp only [F,k]
      rw [Achart]
    exact e.trans (Gg z y).symm
  have ht : ∀z∈O∩k.target,dt z (T z)=1 ∧ ∀v,dt z (J z v)=0 := fun z hz=>(fields z hz).2.1
  have hn : ∀z∈O∩k.target,
      let g:=knActualOriginalSectionTransformedMetricCLM (G z) (T z) (dt z) (Complex.normSq ((1-Er z)/2))
      g (ν z) (ν z)= -1 ∧ (∀v,g (ν z) (J z v)=0) ∧ 0< -(g (ν z) (T z)) := by
    intro z hz
    simp only [equal z]
    exact (fields z hz).2.2.1
  have hr : ∀z∈O∩k.target,
      let g:=knActualOriginalSectionTransformedMetricCLM (G z) (T z) (dt z) (Complex.normSq ((1-Er z)/2))
      (slot (k.symm z)).n= -(g (ν z) (T z)) ∧ (slot (k.symm z)).p= -(knActualReducedErnstValueAt (Er z)).re := by
    intro z hz
    simp only [equal z]
    exact (fields z hz).2.2.2.1
  have xK:x∈K.chart.target:=by
    rw [←Achart]
    exact xo
  obtain ⟨_,_,W,n,_,wo,hx,wt,ns,_,nz,_,_,nread,_⟩:=
    the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
      Cut π A p ip d dp O oo Subset.rfl G T (fun _=>eAxis 0) ν dt J Er slot bs ts contDiffOn_const js ar bi R.roof odd
      (ContinuousLinearEquiv.refl ℝ E) (fun _=>Iff.rfl) xo zero cut regRoof rfl tSlots.1 tSlots.2 good
      (by rw [Agram]; exact Kpos x xK)
      plusGram ht hn hr
  have axisTurn:actualFaceReflectLinear (eAxis 0)= -eAxis 0:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [actualFaceReflectLinear_slot,eAxis,
      show actualGraphFaceMetricSign 0=(-1:ℝ) by rfl,show actualGraphFaceMetricSign 1=(-1:ℝ) by rfl,
      show actualGraphFaceMetricSign 2=(1:ℝ) by rfl,show actualGraphFaceMetricSign 3=(1:ℝ) by rfl]
  let q := fun z=>1+R.rawGram z (R.time z) (R.time z)
  let b := fun z=>R.rawGram z (eAxis 0) (eAxis 0)-
    ((2+R.rawGram z (R.time z) (R.time z))/(q z)^2)*(R.rawGram z (R.time z) (eAxis 0)*R.rawGram z (R.time z) (eAxis 0))
  let sc := fun z=>(chartB R.parameterZero z (eAxis 0) (eAxis 0)/(q z*b z))^2
  let Gb : Cov2 := fun z i j=>sc z*R.parameterZero z i j
  have safe (z:E)(hz:z∈R.ambient):0<q z:=(by norm_num : (0:ℝ)<1/2).trans (time z hz).2.2
  have tm (z:E)(hz:z∈R.ambient):R.rawGram z (eAxis 0) (eAxis 0)<0 ∧ chartB R.parameterZero z (eAxis 0) (eAxis 0)<0 :=
    ⟨(time z hz).1,(time z hz).2.1⟩
  obtain ⟨gS,gR,gpos⟩:=
    the_genuine_signed_canonical_sharp_field_and_the_same_positive_finite_section_write_the_actual_M177_Gauss_Gram_with_no_ambient_tensor_identification
      H N Qe normalized ae be te σ sec k R.writer R.roof (hS.mono (kp.trans useO)) R.ambient R.rawGram R.parameterZero R.time
      (eAxis 0) Bs Ts As axisTurn Tturn (fun z _=>Gturn z) sharpTurn tm safe gap ss backK
      (fun z hz=>into (useO (kp hz))) (fun z hz=>(data z ⟨kp hz,hz⟩).2.2.1)
      (fun z hz=>(data z ⟨kp hz,hz⟩).1)
      (fun z hz a b=>((data z ⟨kp hz,hz⟩).2.2.2.2 a b).1)
      (fun z hz a b=>((data z ⟨kp hz,hz⟩).2.2.2.2 a b).2)
      (fun z hz=>(data z ⟨kp hz,hz⟩).2.2.2.1)
  refine ⟨sharpTurn,⟨Gb,gS,gR,?_⟩,W,n,wo,hx,wt,ns,nz,?_⟩
  · intro z hz
    have floor:sc (j z)=(c30rGlobalL Qe 0 (κ (k.symm z)))^(2/3:ℝ):=(gpos z hz).1
    refine ⟨fun u v=>?_,(gpos z hz).2.trans ?_⟩
    · change chartB Gb (j z) u v=(c30rGlobalL Qe 0 (κ (k.symm z)))^(2/3:ℝ)*chartB R.parameterZero (j z) u v
      rw [←floor,chartB_eval,chartB_eval,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i' _
      dsimp only [Gb]
      ring
    · have y:z∈k.target:=hz
      dsimp only [k] at y
      rw [Achart] at y
      rw [Agram]
      have ful := (Gg z y).symm
      rw [←Achart] at ful
      exact ful
  · intro z hz
    have h₁:= (nread z hz).1
    have h₂:= (hr z ⟨wt hz.1,hz.2⟩).1
    exact h₁.trans (h₂.symm.trans (slots (k.symm z)).1)

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_actual_finite_face_of_the_same_measured_final_section_retains_both_original_metric_reflections_and_its_true_zero_lapse
