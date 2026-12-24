import C30RSeatSpin.OriginalPhysicalAllActualFiniteRoomsMakeOneOriginalAttachedSignedCrossingAtlasR2
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteChamberReadsItsExactInwardGaussFieldsOnItsActualPositiveReceivingChartR4
import C30RSeatSpin.OriginalPhysicalTheSameFiniteGaussSwitchUsesOnlyItsActualFourBilinearFieldsAtTheUnchangedSeamR3

/-! The chart selected by the measured double at a real seam uses its own
physical writer and the global section's actual Gauss fields. The
cutoff is the actual signed finite coordinate there. -/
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
set_option maxHeartbeats 10000000 in
theorem c30rTod2_the_original_chart_chosen_on_the_finite_seam_pays_its_actual_inward_seed_and_zero_flux_from_the_same_uncut_Gauss_Fields
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)
    (w:Q→ℝ)(ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))(c a:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y)
    {U:Set X}[Nonempty U](Cut:ActualPhysicalSphericalSeamNormalCover X I U)
    (π:U≃ₜQ)(ρ:X≃ₜX)(B:Set X)(J₀:B≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (ang:OpenPartialHomeomorph Y Ω)(K:ActualSpinMetricDoubleRoom X)
    (book:C30RTod2OneRegisteredAttachedFiniteCrossing N Qe θ w ch reg c a y R U Cut.originalOpen π ρ B J₀ ang K)
    (A:ActualSpatialMetricAtlas X)(C:ActualSpatialMetricAtlas Q)(P:RestActualNativeSection C H.outside)
    (p:X)(ip:I)(d:ℝ)(dp:0<d)(Achart:A.chart p=K.chart)(Agram:A.metric p=K.gram)
    (zero:A.chart p p 0=0)
    (cut:∀z∈(A.chart p).target,(A.chart p).symm z∈Cut.O ip ∧ Cut.t ip ((A.chart p).symm z)=d*z 0)
    (chart:∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Cut.originalOpen π C p)
    (gram:∀p:U,A.metric p.val=C.metric (π p))
    (t mark:Q→ℝ)(slot:Q→ActualPairSlot)(slotT:∀q,t q=(slot q).t)
    (hand:X→ℝ)(markRead:∀p:U,hand p.val=mark (π p))
    (E₀ Z₀:RestActualSpatialDivergenceField C)
    (Fspin:ActualC30RMarkedSpinLift A)
    (unitHand:∀p,hand p=1∨hand p= -1)
    (spin:∀p z,z∈(A.chart p).target→Fspin.coframe p z=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p z))
    (symA:∀p z,z∈(A.chart p).target→∀i j,A.metric p z i j=A.metric p z j i)
    (posA:∀p z,z∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (η:(m:M)→TVec m):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let D:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ
    let β:MetricField M:=fun m=>(D m).2
    let Ω₀:MetricField M:=fun m=>(D m).1
    let b:((m:M)→TVec m→L[ℝ]ℝ):=fun m=>met m (N.a⁻¹ • H.T m)
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf π C chart gram E₀
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf π C chart gram Z₀
    let tt := actualSpinThresholdFromItsOneOriginalGaussBook π t
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    P.lift=κ →
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=lapse q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re ∧ 0<lapse q) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q i,E₀.vector q (C.chart q q) i=mark q*
      restActualSpatialCyclicDensity (P.nativeForm β q (C.chart q q)) i/actualHorizontalChartDensity (C.metric q) (C.chart q q)) →
    Z₀.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω₀ b →
    ∃seed:ActualFixedOriginalPhysicalInwardRoomSeed A U Cut.originalOpen tt E' Z' p,
      tt p=0 ∧ seed.t₀ (A.chart p p)=tt p ∧
        (fderiv ℝ (Cut.signed∘(A.chart p).symm) (A.chart p p)) (WithLp.toLp 2 (seed.Z₀ (A.chart p p)))=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met D β Ω₀ b E' Z' tt lapse pl sec ss unit normal slots cf cb electric rotation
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
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,kf,kb,Gg,sub,event⟩:=book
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
  obtain ⟨_,_,_,_,_,Tturn,Gturn,_,_,_,mix,Wo,_,hS,into,odd,_,_,_,_,_,_,Ωs,βs,sh,alt,_,_,_⟩:=R.actual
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
  have goodRows(z:V)(hz:z∈O∩k.target):
      actualNativeFiniteFaceGram (nativeOriginalEndCylinderRankForm (G z) (T z) (Complex.normSq (U₁ z)))
        (fun i=>J z (endUnitAxis i))=A.metric p z:=
    (fields z hz).1.trans (by
      have y:z∈k.target:=hz.2
      dsimp only [k] at y
      rw [Achart] at y
      rw [Agram]
      have e:restMassActualNativeSpatialSectionPull F met z=
          restMassActualNativeSpatialSectionPull
            (κ∘(actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen π K.chart).symm) met z:=by
        dsimp only [F,k]
        rw [Achart]
      exact e.trans (Gg z y).symm)
  have jreg:DifferentiableAt ℝ R.roof x:=
    ((hS x (useO xo)).contDiffAt (Wo.mem_nhds (useO xo))).differentiableAt (by simp)
  have sameLift:P.lift∘k.symm=F:=congrArg (fun f:Q→M=>f∘k.symm) pl
  refine c30rTod2_the_true_finite_Gauss_switch_builds_its_original_inward_seed_from_the_four_actual_bilinear_rows_without_an_auxiliary_Hodge_matrix
    Cut π C P chart gram t mark slot slotT hand markRead E₀ Z₀ β Ω₀ b electric rotation cf cb Fspin unitHand spin symA posA
    p ip d dp O oo Subset.rfl G T (fun _=>eAxis 0) ν dt J Er Phi raw N.a⁻¹ θ (R.electric∘j) (R.magnetic∘j)
    gs ts contDiffOn_const js Erre Erim R.roof odd xo zero cut jreg rfl timeEven turn (mix (j x) hit j₀ j₁)
    safe forK backK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simpa only [equal z] using goodRows z hz
  · exact fun z hz=>(fields z hz).2.1
  · intro z hz
    simpa only [equal z] using (fields z hz).2.2.1
  · intro z hz
    simpa only [equal z] using (fields z hz).2.2.2.1
  · intro i h
    rw [eqU]
    exact (βs i h).mono useO
  · intro i h
    rw [eqU]
    exact (Ωs i h).mono useO
  · exact fun i=>(sh i).mono useO
  · intro z hz i j
    simp only [equal z]
    exact alt z (useO hz) i j
  · intro z hz
    rw [sameLift]
    have read := (fields z hz).2.2.2.2
    refine ⟨?_,?_,?_⟩
    · simp only [equal z]
      exact read.1
    · simp only [equal z]
      exact read.2.1
    · exact read.2.2

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_original_chart_chosen_on_the_finite_seam_pays_its_actual_inward_seed_and_zero_flux_from_the_same_uncut_Gauss_Fields

