import C30RSeatSpin.OriginalPhysicalTheActualFiniteGaussGraphWithItsOriginalFourFaceFieldsProducesTheMeasuredInwardSeedR2
import C30RSeatSpin.OriginalPhysicalTheActualPositiveFiniteScreenPaysItsOwnFourSeamMixedZerosAndInwardShiftCoefficientR2

/-! The exact original four alternating bilinear fields already own
the mixed zero on the actual regular plane. The inward construction
does not need to identify extensions of the ambient Hodge matrices. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic Recovery ChartCovariance PairedGeometry SwitchedFlux
open EMClassification.C30RSeatEnds EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000

variable {M Q X I : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q] [ChartedSpace SpaceModel X]
  {A : ActualSpatialMetricAtlas X} {D : Set M}


private theorem tod2_the_regular_ambient_fixed_plane_has_its_literal_two_zero_slots
    (v:SpaceTimeModel):actualFaceReflectLinear v=v ↔ v 0=0 ∧ v 1=0:=by
  constructor
  · intro e
    have u:=congrArg (fun x:SpaceTimeModel=>x 0) e
    have w:=congrArg (fun x:SpaceTimeModel=>x 1) e
    change actualFaceReflectLinear v 0=v 0 at u
    change actualFaceReflectLinear v 1=v 1 at w
    rw [actualFaceReflectLinear_slot,show actualGraphFaceMetricSign 0=(-1:ℝ) by rfl,neg_one_mul] at u
    rw [actualFaceReflectLinear_slot,show actualGraphFaceMetricSign 1=(-1:ℝ) by rfl,neg_one_mul] at w
    exact ⟨by linarith only [u],by linarith only [w]⟩
  · intro h
    apply PiLp.ext
    intro i
    rw [actualFaceReflectLinear_slot]
    fin_cases i
    · change actualGraphFaceMetricSign 0 * v 0=v 0
      rw [h.1,mul_zero]
    · change actualGraphFaceMetricSign 1 * v 1=v 1
      rw [h.2,mul_zero]
    · exact one_mul _
    · exact one_mul _

set_option maxHeartbeats 8500000 in
theorem c30rTod2_the_true_finite_Gauss_switch_builds_its_original_inward_seed_from_the_four_actual_bilinear_rows_without_an_auxiliary_Hodge_matrix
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
    (w : SpaceModel→ℝ) (odd : ∀z,w (actualGraphFaceReflect z)= -w z) :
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
    J x=fderiv ℝ (actualStationaryGraphWrittenInclusion w) x →
    actualFaceReflectLinear (T x)=T x →
    (∀u v,B x (actualFaceReflectLinear u) (actualFaceReflectLinear v)=B x u v) →
    (∀(u v:SpaceTimeModel),u 2=0→u 3=0→v 0=0→v 1=0→∀k:Ix4,raw x k u v=0) →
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
  intro x k Φ E' Z' t₀ ell U₀ q d G₀ G h L C' Γ B' s xo xz cut dw jx tfixed turn mixed good kf kb rH clock current sread
    βsmooth Ωsmooth ssmooth alt row
  let Q0:=ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have axes (v:SpaceTimeModel):(Q0 v 0=0 ∧ Q0 v 1=0)↔v 0=0 ∧ v 1=0:=Iff.rfl
  have j0:J x=Q0.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x):=jx
  have tSlots: T x 0=0 ∧ T x 1=0:=
    (tod2_the_regular_ambient_fixed_plane_has_its_literal_two_zero_slots (T x)).mp tfixed
  have hpos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v :=
    posA p x (ot xo)
  obtain ⟨h0,ellR,W,N,tS,wo,w₀,wO,_,tSm,_,tZero,GramPos,slotRead,_⟩ :=
    the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
      Cut e A p i c cp O oo ot B T K ν dt J Er slot bs ts ks js ar bi w odd Q0 axes
      xo xz cut dw j0 tSlots.1 tSlots.2 good hpos rH clock current sread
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
  have Xpos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v := GramPos x w₀
  obtain ⟨mat,quad,shift,kc,coef⟩:=
    the_actual_finite_Gauss_shift_and_curvature_supply_the_required_original_raw_four_field_rows_of_the_same_zero_inward_face
      (B x) (T x) (J x) (U₀ x) (Phi x) (raw x) α θ (ea x) (eb x) Uneq qp Xpos
  have ellEq (v:SpaceModel):ell v=0↔v 0=0:=by
    rw [ellR,mul_eq_zero]
    exact or_iff_right cp.ne'
  have screen:
      ∀v:SpaceTimeModel,v∈ell.ker.map (J x).toLinearMap ↔ v 0=0 ∧ v 1=0:=by
    rw [j0]
    exact the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel
      w x xz odd dw Q0 axes ell ellEq
  have plane (v:SpaceTimeModel):(∃a:SpaceModel,a 0=0 ∧ J x a=v)↔actualFaceReflectLinear v=v:=by
    rw [tod2_the_regular_ambient_fixed_plane_has_its_literal_two_zero_slots v,←screen v]
    constructor
    · rintro ⟨a,h,e⟩
      exact Submodule.mem_map.mpr ⟨a,(ellEq a).mpr h,e⟩
    · intro h
      obtain ⟨a,ha,e⟩:=Submodule.mem_map.mp h
      exact ⟨a,(ellEq a).mp ha,e⟩
  obtain ⟨⟨v₀,Tread,seam⟩,_,mixed'⟩:=
    c30rTod2_the_actual_even_angular_plane_and_its_positive_rank_metric_give_all_four_original_seam_mixed_zeros_and_the_true_shift_coefficient
      (B x) (T x) (d x) dp (good x xo).1 (J x) ell c cp ellR plane turn tfixed (raw x) mixed quad
  have actualGram:A.metric p x=actualNativeFiniteFaceGram
      (actualNativeFiniteFaceRankMetric (B x) (T x) (d x) 1) (fun i=>J x (endUnitAxis i)):=
    h0.symm.trans mat
  obtain ⟨off,center⟩:=
    the_same_open_half_Gauss_fields_supply_the_native_centered_inward_seed_registration_without_any_separate_measured_currents
      U Cut.originalOpen e C P chart gram t mark hand markRead E Z β Ω b electric rotation cf cb p W tS B' Γ s kf kb positiveRows
  obtain ⟨seed₀,sw,st,sE,sZ⟩:=
    the_same_actual_finite_comparison_room_builds_its_smooth_native_inward_currents_from_the_original_centered_Gauss_rows_and_the_same_measured_spin_hand
      U Cut.originalOpen t₀ E' Z' Fspin hand unit spin symA posA p W wo w₀ (wO.trans ot) tS tSm B' Γ s
      (fun i j=>(βsmooth i j).mono wO) (fun i j=>(Ωsmooth i j).mono wO) (fun i=>(ssmooth i).mono wO)
      (fun y hy=>alt y (wO hy)) center
  have allRows:=
    the_same_center_registered_signed_inward_seed_reads_all_of_its_actual_overlap_Gauss_slots
      U Cut.originalOpen t₀ E' Z' Fspin hand unit spin symA posA p W (wO.trans ot) tS B' Γ s
      (fun y hy=>alt y (wO hy)) seed₀ sw st sE sZ
  obtain ⟨seed,_,_,_,paid⟩:=
    the_same_actual_finite_reflecting_room_constructs_its_original_inward_seed_and_zero_seam_trace_using_the_canonical_physical_Gram
      U Cut.originalOpen t₀ Cut.signed E' Z' p W wo w₀ (wO.trans ot) tS tSm B' Γ s (hand p)
      (fun i j=>(βsmooth i j).mono wO) (fun i j=>(Ωsmooth i j).mono wO) (fun i=>(ssmooth i).mono wO)
      (fun y hy=>alt y (wO hy)) allRows
      (fun hp=>⟨off p hp,tZero,B x,T x,d x,1,q x/d x,J x,v₀,raw x,kc,dp,by simpa only [one_mul] using qp,
        (good x xo).2.2.2,Tread,seam,actualGram,quad,shift,coef,mixed'⟩)
  exact ⟨seed,paid notin⟩

end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinEnd.C30RSeatSpin.c30rTod2_the_true_finite_Gauss_switch_builds_its_original_inward_seed_from_the_four_actual_bilinear_rows_without_an_auxiliary_Hodge_matrix
