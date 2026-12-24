import C30RSeatSpin.OriginalPhysicalTheSameOddSignedGraphAndItsOriginalPositiveGaussBookGiveTheActualMeasuredDoubleInwardSeed
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredFiniteCutAndPositiveGramProduceTheTrueSignedInwardSwitch
import C30RSeatSpin.OriginalPhysicalTheSameFiniteGaussCurvatureAndShiftHaveTheExactRawFourFieldFaceRowsForTheZeroInwardTraceR3

/-! The one signed graph of an actual finite cap now supplies the
measured inward seed without an external threshold extension or a
separately supplied mixed-row expansion. Its real Gauss fields are
read on the original positive chart, its four raw spacetime fields
give the exact finite angular row, and its own regular time axis
produces the signed continuation of the original pair-slot switch. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic Recovery ChartCovariance PairedGeometry SwitchedFlux
open EMClassification.C30RSeatEnds EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7200

variable {M Q X I : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q] [ChartedSpace SpaceModel X]
  {A : ActualSpatialMetricAtlas X} {D : Set M}

theorem the_one_true_finite_Gauss_graph_and_its_original_four_signed_fields_produce_the_actual_inward_seed_on_the_unchanged_marked_face
    {U : Set X} [Nonempty U] (Cut : ActualPhysicalSphericalSeamNormalCover X I U)
    (e : U≃ₜ Q) (C : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection C D)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Cut.originalOpen e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (t mark : Q→ℝ) (slot : Q→ActualPairSlot) (slotT : ∀q,t q=(slot q).t)
    (hand : X→ℝ) (markRead : ∀u : U,hand u.val=mark (e u))
    (E Z : RestActualSpatialDivergenceField C)
    (β Ω : MetricField M) (b : (z:M)→TVec z→L[ℝ]ℝ)
    (electric : ∀q i,E.vector q (C.chart q q) i=mark q*
      restActualSpatialCyclicDensity (P.nativeForm β q (C.chart q q)) i/actualHorizontalChartDensity (C.metric q) (C.chart q q))
    (rotation : Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b)
    (cf : ∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)
    (cb : ∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)
    (Fspin : ActualC30RMarkedSpinLift A)
    (unit : ∀p,hand p=1 ∨ hand p= -1)
    (spin : ∀p y,y∈(A.chart p).target→Fspin.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (symA : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (posA : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p : X) (i : I) (c : ℝ) (cp : 0<c)
    (O : Set SpaceModel) (oo : IsOpen O) (ot : O⊆(A.chart p).target)
    (B : SpaceModel→ChartBilinear) (T K ν : SpaceModel→SpaceTimeModel)
    (dt : SpaceModel→SpaceTimeModel→L[ℝ]ℝ) (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel)
    (Er Phi : SpaceModel→ℂ) (raw : SpaceModel→Ix4→ChartBilinear)
    (α θ : ℝ) (ea eb : SpaceModel→ℝ)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ks : ContDiffOn ℝ ∞ K O)
    (js : ContDiffOn ℝ ∞ J O)
    (ar : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).re) O)
    (bi : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).im) O)
    (w : SpaceModel→ℝ) (odd : ∀z,w (actualGraphFaceReflect z)= -w z)
    (Q0 : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (axes : ∀v : SpaceTimeModel,(Q0 v 0=0 ∧ Q0 v 1=0)↔v 0=0 ∧ v 1=0)
    (g Fraw Kraw : Cov2) (z : SpaceTimeModel) (sg : ℝ) (sgn : sg=1 ∨ sg= -1)
    (split : c30rTod6ActualTensorIsSplit (g z))
    (screen : ∀v : SpaceTimeModel,v 0=0→v 1=0→v≠0→0<chartB g z v v)
    (four : c30rTod6PhysicalEndMixedRows g Fraw Kraw z) :
    let x := A.chart p p
    let k := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen e (A.chart p)
    let Φ := P.lift ∘ k.symm
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
    let ell := fderiv ℝ (Cut.signed∘(A.chart p).symm) x
    let U₀ := fun y=>(1-Er y)/2
    let q := fun y=>1+B y (T y) (T y)
    let d := fun y=>Complex.normSq (U₀ y)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let G := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    let h := fun y=>actualNativeFiniteFaceGram (G₀ y) (fun j=>J y (endUnitAxis j))
    let L := fun y i=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y (endUnitAxis i))
    let C' := fun y=>actualFiniteSignedPhaseAndADMCorrectedInputs (raw y) α θ (ea y) (eb y)
    let Γ := fun y i j=>∑ k : Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U₀ y) (Phi y) (q y) k*
      C' y k (L y i) (L y j)
    let B' := fun y i j=>trueFinitePairedElectricFormValue (U₀ y) (Phi y) (q y) (C' y) (L y i) (L y j)
    let s := fun y i=>B y (T y) (J y (endUnitAxis i))/q y
    x∈O → x 0=0 →
    (∀y∈O,(A.chart p).symm y∈Cut.O i ∧ Cut.t i ((A.chart p).symm y)=c*y 0) →
    DifferentiableAt ℝ w x →
    J x=Q0.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x) →
    T x 0=0 → T x 1=0 →
    B x=chartB g z →
    raw x = ![chartB Fraw z,chartB (writtenFixedHodge g Fraw sg) z,chartB Kraw z,
      chartB (writtenFixedHodge g Kraw sg) z] →
    (∀y∈O,0<q y ∧ 0<(U₀ y).re ∧ B y (K y) (K y)<0 ∧ ∀a b,B y a b=B y b a) →
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    (∀y∈O∩k.target,h y=A.metric p y) →
    (∀y∈O∩k.target,dt y (T y)=1 ∧ ∀v,dt y (J y v)=0) →
    (∀y∈O∩k.target,G y (ν y) (ν y)= -1 ∧ (∀v,G y (ν y) (J y v)=0) ∧
      0< -(G y (ν y) (T y))) →
    (∀y∈O∩k.target,(slot (k.symm y)).n= -(G y (ν y) (T y)) ∧
      (slot (k.symm y)).p= -(knActualReducedErnstValueAt (Er y)).re) →
    (∀i₁ j₁,ContDiffOn ℝ ∞ (fun y=>B' y i₁ j₁) O) →
    (∀i₁ j₁,ContDiffOn ℝ ∞ (fun y=>Γ y i₁ j₁) O) →
    (∀i₁,ContDiffOn ℝ ∞ (fun y=>s y i₁) O) →
    (∀y∈O,∀i₁ j₁,B' y i₁ j₁= -B' y j₁ i₁) →
    (∀y∈O∩k.target,restMassActualNativeSpatialSectionPull Φ β y=B' y ∧
      restMassActualNativeSpatialSectionPull Φ Ω y=Γ y ∧
      (fun j=>b (Φ y) (mfderiv NativeSpaceModel STModel Φ y (endUnitAxis j)))=s y) →
    ∃seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Cut.originalOpen t₀ E' Z' p,
      t₀ p=0 ∧ seed.t₀ x=t₀ p ∧ ell (WithLp.toLp 2 (seed.Z₀ x))=0 := by
  intro x k Φ E' Z' t₀ ell U₀ q d G₀ G h L C' Γ B' s xo xz cut dw jx tZ tO Bx rx good kf kb rH clock current sread
    βsmooth Ωsmooth ssmooth alt row
  have hpos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v :=
    posA p x (ot xo)
  obtain ⟨h0,ellR,W,N,tS,wo,w₀,wO,_,tSm,_,tZero,GramPos,slotRead,_⟩ :=
    the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
      Cut e A p i c cp O oo ot B T K ν dt J Er slot bs ts ks js ar bi w odd Q0 axes
      xo xz cut dw jx tZ tO good hpos rH clock current sread
  have positiveRows (y : SpaceModel) (hy : y∈W∩k.target) :
      tS y=t (k.symm y) ∧ restMassActualNativeSpatialSectionPull Φ β y=B' y ∧
      restMassActualNativeSpatialSectionPull Φ Ω y=Γ y ∧
      (fun j=>b (Φ y) (mfderiv NativeSpaceModel STModel Φ y (endUnitAxis j)))=s y :=
    ⟨(slotRead y hy).2.trans (slotT _).symm,row y ⟨wO hy.1,hy.2⟩⟩
  have inv : (A.chart p).symm x=p := (A.chart p).left_inv (A.memSource p)
  obtain ⟨ui,ti⟩ := cut x xo
  rw [inv] at ui ti
  have zCut : Cut.signed p=0 := by
    rw [Cut.read i p ui,ti,xz,mul_zero]
    exact actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.1
      0 (by norm_num)
  have notin : p∉U := fun hp=>(ne_of_gt ((Cut.positive p).mpr hp)) zCut
  have Uneq : U₀ x≠0 := by
    intro h0u
    have er0 : (U₀ x).re=0 := by rw [h0u]; exact Complex.zero_re
    exact (ne_of_gt (good x xo).2.1) er0
  have dp : 0<d x := Complex.normSq_pos.mpr Uneq
  have qp : q x≠0 := (good x xo).1.ne'
  let J0 := Q0.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x)
  have j0Eq : J x=J0 := jx
  let R0 := actualNativeFiniteFaceRankMetric (chartB g z) (T x) (d x) 1
  let raw0 : Ix4→ChartBilinear :=
    ![chartB Fraw z,chartB (writtenFixedHodge g Fraw sg) z,chartB Kraw z,
      chartB (writtenFixedHodge g Kraw sg) z]
  have rawZero : raw x=raw0 := rx
  have Xpos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v := GramPos x w₀
  have stuff :=
    the_actual_finite_Gauss_shift_and_curvature_supply_the_required_original_raw_four_field_rows_of_the_same_zero_inward_face
      (B x) (T x) (J x) (U₀ x) (Phi x) (raw x) α θ (ea x) (eb x) Uneq qp Xpos
  obtain ⟨mat,quad,shift,kc,coef⟩ := stuff
  have sameR : actualNativeFiniteFaceRankMetric (B x) (T x) (d x) 1=R0 :=
    congrArg (fun B₀=>actualNativeFiniteFaceRankMetric B₀ (T x) (d x) 1) Bx
  have qR : 1+1*chartB g z (T x) (T x)≠0 := by
    rw [one_mul,←Bx]
    exact qp
  have sym (a b : SpaceTimeModel) : chartB g z a b=chartB g z b a := by
    rw [←Bx]
    exact (good x xo).2.2.2 a b
  have actualGram : A.metric p x=actualNativeFiniteFaceGram R0 (fun i=>J0 (endUnitAxis i)) := by
    rw [←h0,←j0Eq,←sameR]
    exact mat
  have actualQuad (v : SpaceModel) (vn : v≠0) : 0<R0 (J0 v) (J0 v) := by
    rw [←sameR,←j0Eq]
    exact quad v vn
  have actualShift (j : Ix3) : s x j=(q x/d x)*R0 (T x) (J0 (endUnitAxis j)) := by
    rw [←sameR,←j0Eq]
    exact shift j
  have actualCoef (i₁ j₁ : Ix3) :
      Γ x i₁ j₁=∑ a : Ix4,kc a*raw0 a
        (((actualNativeFiniteFaceTangentialRank (chartB g z) (T x) 1).comp J0) (endUnitAxis i₁))
        (((actualNativeFiniteFaceTangentialRank (chartB g z) (T x) 1).comp J0) (endUnitAxis j₁)) := by
    rw [←Bx,←j0Eq,←rawZero]
    exact coef i₁ j₁
  obtain ⟨seed,_,_,_,htrace⟩ :=
    the_same_actual_positive_Gauss_book_and_its_own_odd_signed_finite_graph_pay_the_original_measured_Dirac_inward_seed_at_that_unchanged_zero_face
      U Cut.originalOpen e C P chart gram t mark hand markRead E Z β Ω b electric rotation cf cb Fspin
      unit spin symA posA Cut p notin W wo w₀ (wO.trans ot) tS B' Γ s tSm
      (fun i j=>(βsmooth i j).mono wO) (fun i j=>(Ωsmooth i j).mono wO) (fun i=>(ssmooth i).mono wO)
      (fun y hy=>alt y (wO hy)) kf kb positiveRows
      ⟨tZero,zCut,i,O,c,w,Q0,g,Fraw,Kraw,z,sg,T x,d x,1,q x/d x,kc,oo,xo,cp,cut,odd,dw,axes,
        sgn,split,screen,four,tZ,tO,dp,qR,sym,actualGram,actualQuad,actualShift,actualCoef⟩
  exact ⟨seed,htrace⟩

#print axioms the_one_true_finite_Gauss_graph_and_its_original_four_signed_fields_produce_the_actual_inward_seed_on_the_unchanged_marked_face
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
