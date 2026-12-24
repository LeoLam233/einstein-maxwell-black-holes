import C30RTod6TheOriginalFourHorizontalMaxwellVectorsAndTheirCurvatureAreNormalAndBothTrueShiftsAreTangentInTheSameFiniteFaceGram
import C30RTod6TheRealOrientedFourFormsOnEveryChosenFiniteAngularWriterRetainTheirOppositeRowsAtItsOwnZeroSection
import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteMetricHasItsTotallyGeodesicSphereAndExactNormalSplittingR3
import C30RSeatSpin.OriginalPhysicalTheActuallySelectedFiniteCrossingChartPaysTheInwardSeedOfItsOwnMeasuredGaussDoubleR3
import C30RSeatSpin.OriginalPhysicalTheSameSignedSharpFieldAndItsActualRegularScaleWriteTheMeasuredFiniteGaussGramWithoutEquatingAmbientMetricsR4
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

private theorem privateFiniteRegularAxesOW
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

/-- Literal three-dimensional horizontal Hodge vectors and the actual
raised curvature on the raised stationary one-form, in the chosen Gram. -/
def C30RTod6TheFourHorizontalVectorsAndBothShiftsHaveTheirOriginalFiniteBoundaryDirections
    (B:ChartBilinear)(T:E)(J:V→L[ℝ]E)(raw:Ix4→ChartBilinear)
    (α θ ea eb:ℝ)(U φ:ℂ)(g:SpinRealMatrix):Prop:=
    let rank:=actualNativeFiniteFaceRankMetric B T (Complex.normSq U) 1
    let h:=actualNativeFiniteFaceGram rank (fun i=>J (endUnitAxis i))
    let L:=(actualNativeFiniteFaceTangentialRank B T 1).comp J
    let C:=actualFiniteSignedPhaseAndADMCorrectedInputs raw α θ ea eb
    let F:=fun a i j=>c30rTod6FiniteHorizontalComplexPair U φ C (L (endUnitAxis i)) (L (endUnitAxis j)) a
    let curv:SpinRealMatrix:=fun i j=> -(2*Complex.normSq U/(1+B T T))*
        ((F 1 i j).re+(φ/U).re*(F 0 i j).re+(φ/U).im*(F 0 i j).im)
    let b:Tangent:=fun i=>B T (J (endUnitAxis i))/(1+B T T)
    let X:=h⁻¹ *ᵥ b
    let Z:=h⁻¹ *ᵥ (curv *ᵥ X)
    h=g ∧ ∀hand:ℝ,
       (∀a:Fin 2,∀m:Bool,∀v:Tangent,v 0=0→∑i:Ix3,∑j:Ix3,
          c30rTod6FiniteHorizontalMaxwellVector hand h (F a) m i*g i j*v j=0) ∧
       (∀v:Tangent,v 0=0→∑i:Ix3,∑j:Ix3,
          (hand*restActualSpatialCyclicDensity curv i/Real.sqrt h.det)*g i j*v j=0) ∧
       X 0=0 ∧ Z 0=0

set_option maxRecDepth 15000 in
theorem c30rTod6_the_actual_signed_Gauss_face_of_this_same_physical_finite_end_reads_the_four_Maxwell_normals_and_the_curvature_normal_and_both_tangent_stationary_shifts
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
    let x:=A.chart p p
    let j:=actualStationaryGraphWrittenInclusion R.roof
    let U₁:=c30rTod2FiniteInwardAmbientGraphErnst N R.rawGram R.time R.electric R.magnetic R.twist j
    let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge N.a⁻¹ (R.electric (j x)) (R.magnetic (j x))
    C30RTod6TheFourHorizontalVectorsAndBothShiftsHaveTheirOriginalFiniteBoundaryDirections
      (R.rawGram (j x)) (N.a⁻¹ • R.time (j x)) (fderiv ℝ j x) (fun i=>R.rawForms i (j x)) N.a⁻¹ θ
      (R.electric (j x)) (R.magnetic (j x)) (U₁ x) φ (A.metric p x):=by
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
  obtain ⟨_,_,_,_,_,_,_,_,coord,_,cmp,syK,Kpos,kf,kb,Gg,sub,event⟩:=book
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
  obtain ⟨h0,ellR,W,n,_,wo,hx,wt,ns,_,nz,_,GramPos,nread,_⟩:=
    the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
      Cut π A p ip d dp O oo Subset.rfl G T (fun _=>eAxis 0) ν dt J Er slot gs ts contDiffOn_const js Erre Erim R.roof odd
      (ContinuousLinearEquiv.refl ℝ E) (fun _=>Iff.rfl) xo zero cut regRoof rfl tSlots.1 tSlots.2 safe
      (by rw [Agram]; exact Kpos x xK)
      plusGram ht hn hr
  let ell:=fderiv ℝ (Cut.signed∘(A.chart p).symm) x
  let U₂:=(1-Er x)/2
  have Uneq:U₂≠0:=by
    intro hi
    have zr:U₂.re=0:=by rw [hi];rfl
    exact (safe x xo).2.1.ne' zr
  have dpos:0<Complex.normSq U₂:=Complex.normSq_pos.mpr Uneq
  have qpos:0<1+G x (T x) (T x):=(safe x xo).1
  have Xpos:=GramPos x hx
  obtain ⟨mat,quad,_,_,_⟩:=the_actual_finite_Gauss_shift_and_curvature_supply_the_required_original_raw_four_field_rows_of_the_same_zero_inward_face
    (G x) (T x) (J x) U₂ (Phi x) (raw x) N.a⁻¹ θ (R.electric (j x)) (R.magnetic (j x)) Uneq qpos.ne' Xpos
  let Q₀:=ContinuousLinearEquiv.refl ℝ E
  have axes (v:E):(Q₀ v 0=0 ∧ Q₀ v 1=0)↔v 0=0 ∧ v 1=0:=Iff.rfl
  have j0:J x=Q₀.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion R.roof) x):=rfl
  have ellEq(v:V):ell v=0↔v 0=0:=by
    rw [ellR,mul_eq_zero];exact or_iff_right dp.ne'
  have screen:∀v:E,v∈ell.ker.map (J x).toLinearMap ↔ v 0=0 ∧ v 1=0:=by
    rw [j0]
    exact the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel R.roof x zero odd regRoof Q₀ axes ell ellEq
  have plane(v:E):(∃t:V,t 0=0 ∧ J x t=v)↔Rr v=v:=by
    rw [privateFiniteRegularAxesOW v,←screen v]
    constructor
    · rintro ⟨t,h,e⟩;exact Submodule.mem_map.mpr ⟨t,(ellEq t).mpr h,e⟩
    · intro h;obtain ⟨t,ht,e⟩:=Submodule.mem_map.mp h;exact ⟨t,(ellEq t).mp ht,e⟩
  obtain ⟨⟨v₀,Tread,seam⟩,_,mixed⟩:=
    c30rTod2_the_actual_even_angular_plane_and_its_positive_rank_metric_give_all_four_original_seam_mixed_zeros_and_the_true_shift_coefficient
      (G x) (T x) (Complex.normSq U₂) dpos qpos (J x) ell d dp ellR plane turn timeEven (raw x) (mix (j x) hit j₀ j₁) quad
  have hxK:p∈K.chart.source:=by rw [←Achart];exact A.memSource p
  have hzK:K.chart p 0=0:=by rw [←Achart];exact zero
  have hsplit:=c30rTod2_the_same_actual_crossing_and_its_true_reflected_copy_force_its_own_normal_angular_gram_and_levi_civita_slots
    K ρ (fun z hz=>(coord z hz).2) cmp syK Kpos p hxK hzK
  have actualGram:A.metric p x=actualNativeFiniteFaceGram (actualNativeFiniteFaceRankMetric (G x) (T x) (Complex.normSq U₂) 1) (fun i=>J x (endUnitAxis i)):=h0.symm.trans mat
  have cross(i:Fin 2):actualNativeFiniteFaceGram (actualNativeFiniteFaceRankMetric (G x) (T x) (Complex.normSq U₂) 1) (fun i=>J x (endUnitAxis i)) 0 i.succ=0:=by
    rw [←actualGram,Agram];change K.gram ((A.chart p) p) 0 i.succ=0;rw [Achart];exact (hsplit.2.1 i).1
  obtain ⟨_,_,t,tp,tO,reach⟩:=the_same_literal_positive_quotient_chart_has_the_connected_original_regular_half_and_approaches_its_true_zero_cut Cut ip π (A.chart p) x zero d dp O oo xo Subset.rfl cut
  have inHalf:x∈closure (R.spatial ∩ j ⁻¹' R.positiveWedge):=by
    apply closure_mono (s:=Metric.ball x t∩k.target) _ (reach t tp le_rfl).2.2.1
    intro z hz
    exact ⟨useO (tO hz.1),(data z ⟨tO hz.1,hz.2⟩).2.1⟩
  have alternate:=(c30rTod6_the_same_registered_finite_fields_keep_their_reversed_physical_rows_from_their_actual_positive_side_up_to_each_zero_angular_mark N Qe θ w ch reg c y R).1 x (useO xo) inHalf
  change C30RTod6TheFourHorizontalVectorsAndBothShiftsHaveTheirOriginalFiniteBoundaryDirections
      (G x) (T x) (J x) (raw x) N.a⁻¹ θ (R.electric (j x)) (R.magnetic (j x)) (U₁ x) (Phi x) (A.metric p x)
  rw [←equal x]
  refine ⟨actualGram.symm,?_⟩
  intro hand
  rw [actualGram]
  exact c30rTod6_the_original_four_mixed_zero_rows_in_the_same_true_finite_Gram_force_both_actual_Maxwell_pairs_and_the_curvature_normal_and_both_raised_shifts_tangent
    (G x) (T x) (J x) ell d dp ellR v₀ Tread seam (raw x) N.a⁻¹ θ
    (R.electric (j x)) (R.magnetic (j x)) hand U₂ (Phi x) dpos qpos (safe x xo).2.2.2 quad cross mixed (fun i m=>alternate i _ _)
end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_actual_signed_Gauss_face_of_this_same_physical_finite_end_reads_the_four_Maxwell_normals_and_the_curvature_normal_and_both_tangent_stationary_shifts
