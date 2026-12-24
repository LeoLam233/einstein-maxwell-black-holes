import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4
import C30RSeatEndsEachGenuineRimWriterOfTheSameCanonicalGlobalSharpSpacetimeClockAlreadyOwnsTheModTwoCycleFillingOfItsUnchangedIntrinsicAngularLabelR5
import C30RTod5EveryPhysicalRimOfTheOriginalClockChoosesItsActualOldTravelCapWithItsOwnFullPureAngularCancellation
import C30RTod5TheBareOriginalExteriorSolvesItsExactLatePhysicalMaximalGraphAndHasAllActualTwoWayTimelikePathsOnEachSameDoubleR2
import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR10
import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3
import C30RTod5EveryOriginalExtremeOrbitAndTimeHasItsActualSmoothCorotatingReadWithOneOpenLiteralOldDepthGermR3
import C30RTod5TheSameActualDegenerateBufferedWallReadsItsFutureOrientationInTheOriginalSpacetimeByItsFrozenLogSlopeR5
import C30RTod5TheActualFixedComparisonRimsOfTheSameOldSequenceCombineItsTruePhysicalWallAndNativeTimeIntoOneOriginalCoreR4
import C30RTod5TheSameOriginalSolvedOldCofinalHeightsAndTheirActualFixedRimsProduceOneUncutOriginalMaximalLimitWithItsMeasuredNormalR3
import C30RSeatEndsOneUniformPhysicalScaledComparisonTimeApertureOfTheActualOldGlobalProductOnEveryGenuineAngularRayOfItsAlreadyChosenZeroGravityGaussianCapR3
import C30RTod5TheSameFixedHarmonicOuterChartPaysTheActualRetainedOldGraphItsMatchingDeepLogarithmicClockWithoutAnotherFarMarkR2

/-! The actual fixed rim angles of the same already solved physical maximal sequence. -/

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The actual one-piece radial wall is temporal throughout its
unmodified old physical buffer, at every real clock time. The
finite physical angular cone proof and the old graph use one
original product, one radial read and one actual corotating event. -/
theorem c30rTod5_one_actual_extreme_wall_is_future_in_its_original_global_product_throughout_the_entire_unmodified_open_buffer
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(l b width:ℝ)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (es:letI:=H.actualOrbitChartedSpace;ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target)
    (j:ℝ→ℝ×Y→M)(Γ:Y→ℝ)(Φ:Y×ℝ→Y)(P:StationaryFlow Y)
    (up:Bool)(Es:ℝ→ℝ→Y→M)
    (Psm:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×Y=>P.eval z.1 z.2))
    (zero:∀a>l,∀y,(N.product (0,e.symm (a,y))).val=Es (Real.exp (-a)) 0 y)
    (fly:∀r∈Ioo (0:ℝ) width,∀t y,H.flow.eval t (Es r 0 y)=Es r (orientedStationaryTime up 1*t) (P.eval (orientedStationaryTime up 1*t) y))
    (scaled:∀i ε t r y,originalChargedScaledCorotatingEvent j i Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (t,r,y))=
      Es (ε*r) (t/ε) ((chartAt Ω i).symm y))
    (F:Finset Y)(K:Y→Set Y)
    (cover:∀y,∃i∈F,y∈K i)(inside:∀i∈F,K i⊆(chartAt Ω i).source)
    (a₁ b₁ η c m:ℝ)(aPos:0<a₁)(cp:0≤c)(mp:0<m)
    (price:∀i∈F,TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow
      (H:=H) j (c30rTod5OriginalADMAffineClock N) up Γ Φ i (Icc a₁ b₁×ˢ((chartAt Ω i) '' K i)) η c m)
    (ε:ℝ)(ep:ε∈Ioo (0:ℝ) η)
    (U:Set Q)(Uo:IsOpen U)
    (buf:∀q∈U,q∈e.source ∧ l<(e q).1 ∧ Real.exp (-(e q).1)<width ∧ Real.exp (-(e q).1)/ε∈Icc a₁ b₁)
    (timeS:ContMDiffOn STModel RModel ∞ (c30rTod5OriginalADMAffineClock N) H.outside)
    (timeF:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel (c30rTod5OriginalADMAffineClock N) p v))
    (ell:M→ℝ)(ellS:ContMDiffOn STModel RModel ∞ ell (c30rTod5ActualPhysicalSaturation N U))
    (ellRead:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈U→ell p.val=(e (H.actualOrbitProjection p)).1)
    (w:ℝ→ℝ)(ws:ContDiff ℝ ∞ w)(dw:∀r,|r*deriv w r|≤c)(δ:ℝ):
    let T:=c30rTod5OriginalADMAffineClock N
    let h(q:Q):ℝ:=w (Real.exp (-(e q).1)/ε)/ε
    let φ(p:M):ℝ:=T p+(δ-w (Real.exp (-ell p)/ε))/ε
    let S₁:=c30rTod5ActualPhysicalSaturation N U
    ContMDiffOn STModel RModel ∞ φ S₁ ∧
    (∀p∈S₁,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel φ p v)) ∧
    (∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈U→φ p.val=T p.val-h (H.actualOrbitProjection p)+δ/ε):=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro T h φ S₁
  have op:IsOpen S₁:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open N Uo
  have out:S₁⊆H.outside:=by rintro _ ⟨p,_,rfl⟩;exact p.property
  have Xs:ContMDiffOn STModel RModel ∞ (fun p:M=>Real.exp (-ell p)/ε) S₁:=
    (Real.contDiff_exp.contMDiff.comp_contMDiffOn ellS.neg).div_const ε
  have φs:ContMDiffOn STModel RModel ∞ φ S₁:=
    (timeS.mono out).add ((contMDiffOn_const.sub (ws.contMDiff.comp_contMDiffOn Xs)).div_const ε)
  refine ⟨φs,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ v vc
    let t:ℝ:=(N.product.symm p).1
    let q:Q:=(N.product.symm p).2
    have pq:H.actualOrbitProjection p=q:=by
      have eq:=N.orbit t q
      change H.actualOrbitProjection (N.product (N.product.symm p))=q at eq
      rwa [N.product.apply_symm_apply] at eq
    have ev:(N.product (t,q)).val=p.val:=congrArg Subtype.val (N.product.apply_symm_apply p)
    obtain ⟨qe,deep,rp,rng⟩:=buf q hp
    obtain ⟨i,iF,yi⟩:=cover (P.eval (orientedStationaryTime up 1*t) (e q).2)
    let z:=c30rTod5CanonicalTravelSlots.symm
      (orientedStationaryTime up 1*ε*t,Real.exp (-(e q).1)/ε,
        chartAt Ω i (P.eval (orientedStationaryTime up 1*t) (e q).2))
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
    obtain ⟨eq,rr,aa,smo,native⟩:=
      c30rTod5_every_actual_extreme_orbit_event_uses_its_original_normalized_receiver_with_the_same_open_radial_depth_and_smooth_physical_germ
        N e l b width et es j Γ Φ P up Es Psm zero fly scaled ε ep.1 q qe t deep rp i (inside i iF yi)
    change X z=(N.product (t,q)).val at eq
    have val:X z=p.val:=eq.trans ev
    have sat:p.val∈S₁:=⟨p,hp,rfl⟩
    have xsat:X z∈S₁:=val.symm ▸ sat
    have haveK:(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc a₁ b₁×ˢ((chartAt Ω i) '' K i):=by
      change axisRead 1 z=Real.exp (-(e q).1)/ε at rr
      change chargedGaussianAngleProjection z=chartAt Ω i (P.eval (orientedStationaryTime up 1*t) (e q).2) at aa
      exact ⟨rr.symm ▸ rng,aa.symm ▸ mem_image_of_mem _ yi⟩
    have germ:φ∘X=ᶠ[𝓝 z](fun w₀=>T (X w₀)+(δ-w (axisRead 1 w₀))/ε):=by
      have ns:∀ᶠ w₀ in 𝓝 z,X w₀∈S₁:=smo.continuousAt.tendsto.eventually (op.eventually_mem xsat)
      filter_upwards [native,ns] with w₀ hn hs
      obtain ⟨p₁,p₁v,_,rad⟩:=hn
      have P₁:H.actualOrbitProjection p₁∈U:=
        (c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit N U p₁).mp (p₁v ▸ hs)
      change T (X w₀)+(δ-w (Real.exp (-ell (X w₀))/ε))/ε=T (X w₀)+(δ-w (axisRead 1 w₀))/ε
      have p₁v' : X w₀=p₁.val:=p₁v
      rw [p₁v',ellRead p₁ P₁,rad,mul_div_cancel_left₀ _ ep.1.ne']
    have plus:=c30rTod5_the_true_scaled_degenerate_wall_is_future_temporal_in_the_original_spacetime_at_every_point_of_its_physical_cone
      j T up Γ Φ i (Icc a₁ b₁×ˢ((chartAt Ω i) '' K i)) η c m cp mp
      (fun q hq=>aPos.trans_le hq.1.1) (price i iF) ε ep z haveK w ((show ContDiff ℝ ∞ w from ws).differentiable (by simp) _)
      (dw _) δ φ (smo.mdifferentiableAt (by simp))
      ((timeS.contMDiffAt (H.actualOutside_isOpen.mem_nhds (out xsat))).mdifferentiableAt (by simp))
      ((φs.contMDiffAt (op.mem_nhds xsat)).mdifferentiableAt (by simp)) (timeF _ (out xsat)) germ
    change ∀(v:TVec (X z)),FutureCausal H.g H.timeDirection (X z) v→
      0<actualStationaryRealTangent (mfderiv STModel RModel φ (X z) v) at plus
    rw [val] at plus
    exact plus v vc
  · intro p hp
    change T p.val+(δ-w (Real.exp (-ell p.val)/ε))/ε=T p.val-w (Real.exp (-(e (H.actualOrbitProjection p)).1)/ε)/ε+δ/ε
    rw [ellRead p hp,sub_div]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_extreme_wall_is_future_in_its_original_global_product_throughout_the_entire_unmodified_open_buffer



namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The actual extreme end does not need a bounded old height
throughout the whole end. The genuine square-root old envelope
pays all compact heights of a fixed radial buffer and becomes
small in the correctly scaled time. The same true wall therefore
pays every angle on one complete fixed original rim. -/
theorem c30rTod5_the_unmodified_extreme_end_of_the_same_old_sequence_pays_one_whole_original_native_time_rim_beyond_each_depth
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel T p v))
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(l b width:ℝ)(wp:0<width)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (es:letI:=H.actualOrbitChartedSpace;ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target)
    (dep:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)
    (EC:C30RTod5ActualDeepEndClock adm {q:Q|q∈e.source ∧ l<(e q).1} (fun q=>(e q).1))
    (j:ℝ→ℝ×Y→M)(Γ:Y→ℝ)(Φ:Y×ℝ→Y)(P:StationaryFlow Y)
    (up:Bool)(Es:ℝ→ℝ→Y→M)
    (Psm:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×Y=>P.eval z.1 z.2))
    (zero:∀a>l,∀y,(N.product (0,e.symm (a,y))).val=Es (Real.exp (-a)) 0 y)
    (fly:∀r∈Ioo (0:ℝ) width,∀t y,H.flow.eval t (Es r 0 y)=Es r (orientedStationaryTime up 1*t) (P.eval (orientedStationaryTime up 1*t) y))
    (scaled:∀i ε t r y,originalChargedScaledCorotatingEvent j i Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (t,r,y))=
      Es (ε*r) (t/ε) ((chartAt Ω i).symm y))
    (F:Finset Y)(K₁:Y→Set Y)
    (cover:∀y,∃i∈F,y∈K₁ i)(inside:∀i∈F,K₁ i⊆(chartAt Ω i).source)
    (η c m:ℝ)(ηp:0<η)(cp:0<c)(mp:0<m)
    (price:∀i∈F,TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow
      (H:=H) j (c30rTod5OriginalADMAffineClock N) up Γ Φ i (Icc (1/16) 16×ˢ((chartAt Ω i) '' K₁ i)) η c m)
    (q₀:Q)(f:ℕ→Q→ℝ)(O:ℕ→Set Q)
    (ret:∀K:Set Q,IsCompact K→∀ᶠ n in atTop,K⊆O n)
    (B₀:ℝ)
    (bound:∀K:Set Q,IsCompact K→K⊆{q:Q|q∈e.source ∧ l<(e q).1}→
      ∀ᶠ n in atTop,∀q∈K,|f n q|≤B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))):
    ∀a:ℝ,∃s J:ℝ,a<s ∧ 1≤J ∧
      ∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀y:Y,C30RTod5TheActualRetainedOldPageNativeTimeAngle V (e.symm (s,y))≤J:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a
  let a₀:=max a l
  let E₀:=c30rTod5OriginalADMAffineClock N
  have matchT:EqOn E₀ T H.outside:=by
    intro p hp
    let q:H.actualOutsideOpen:=⟨p,(show p∈H.actualOutsideOpen from hp)⟩
    change c30rTod5OriginalADMAffineClock N q.val=T q.val
    have eq:c30rTod5OriginalADMAffineClock N q.val=(N.product.symm q).1:=by
      change Tod3.Recovery.actualRecoveryExtendDOC H (0:ℝ)
        (fun x:H.actualOutsideOpen=>(N.product.symm x).1) q.val=(N.product.symm q).1
      first
      | exact Tod3.Recovery.actual_recovery_extended_DOC_read_on_its_physical_source H 0
          (fun x:H.actualOutsideOpen=>(N.product.symm x).1) q
      | unfold Tod3.Recovery.actualRecoveryExtendDOC
        have hq:q.val∈H.outside:=hp
        exact dite_eq_left hq
    exact eq.trans (congrArg Prod.fst (Tread q))
  have Ts₀:ContMDiffOn STModel RModel ∞ E₀ H.outside:=Ts.congr matchT
  have Tf₀:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel E₀ p v):=by
    intro p hp v vc
    have g:E₀=ᶠ[𝓝 p]T:=(H.actualOutside_isOpen.eventually_mem hp).mono matchT
    rw [g.mfderiv_eq (I:=STModel) (I':=RModel)]
    exact Tf p hp v vc
  obtain ⟨δ,δp,w,ws,wb,dw,flat,pos,neg⟩:=
    c30rTod5_the_true_buffered_ratio_clock_uses_one_fixed_positive_aperture_and_its_strict_two_sided_height_signs c cp
  obtain ⟨ε₁,ε₁p,small⟩:=c30rTod5_the_actual_extreme_square_root_height_bound_is_small_on_the_whole_true_buffered_scaled_ratio_window B₀ δ δp
  let ζ:=min (min η ε₁) (min (width/16) (Real.exp (-max b a₀)/16))
  have ζp:0<ζ:=lt_min (lt_min ηp ε₁p) (lt_min (div_pos wp (by norm_num)) (by positivity))
  let ε:=ζ/2
  have ep:0<ε:=half_pos ζp
  have eζ:ε<ζ:=half_lt_self ζp
  have eη:ε<η:=eζ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e₁:ε<ε₁:=eζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ew:16*ε<width:=by
    have q:=eζ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [q]
  have ed:16*ε<Real.exp (-max b a₀):=by
    have q:=eζ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [q]
  have deep:max b a₀< -Real.log (16*ε):=by
    have q:=Real.log_lt_log (show 0<16*ε by positivity) ed
    rw [Real.log_exp] at q
    linarith only [q]
  let ratio:=c30rTod5OldExtremeRatio e ε
  let K:=c30rTod5OldExtremeRatioRoom e ε (Icc (1/4) 4)
  let V:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/8) 8)
  let B:=c30rTod5OldExtremeRatioRoom e ε (Icc (1/8) 8)
  let U:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/16) 16)
  let s:=-Real.log ε
  let Rim:={q:Q|q∈e.source ∧ (e q).1=s}
  obtain ⟨al,bs,Kc,Vo,Bc,Uo,KV,VB,BU,RK,allR,Ud,r1,edges⟩:=
    c30rTod5_one_unmodified_logarithmic_end_supplies_its_compact_positive_ratio_slab_and_both_original_open_buffers
      e b a₀ ε ep et ((le_max_left _ _).trans_lt deep) ((le_max_right _ _).trans_lt deep)
  have uncut:U⊆{q:Q|q∈e.source ∧ l<(e q).1}:=
    fun q hq=>⟨hq.1,(le_max_right _ _).trans_lt (Ud q hq)⟩
  have ellS:ContMDiffOn STModel RModel ∞ EC.ell (c30rTod5ActualPhysicalSaturation N U):=by
    refine EC.ellS.mono ?_
    intro p hp
    obtain ⟨z,hz,rfl⟩:=hp
    have OY:H.actualOrbitProjection z∈U:=
      (c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit N U z).mp ⟨z,hz,rfl⟩
    exact (c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit adm _ z).mpr (uncut OY)
  have ellRead:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈U→EC.ell p.val=(e (H.actualOrbitProjection p)).1:=by
    intro p hp
    have same:(adm.product.symm p).2=H.actualOrbitProjection p:=by
      have eq:=adm.orbit (adm.product.symm p).1 (adm.product.symm p).2
      change H.actualOrbitProjection (adm.product (adm.product.symm p))=_ at eq
      rw [adm.product.apply_symm_apply] at eq
      exact eq.symm
    have mem:=uncut hp
    rw [←same] at mem
    rw [EC.readEll p mem,same]
  let h(q:Q):ℝ:=w (ratio q)/ε
  let φ(p:M):ℝ:=E₀ p+(δ-w (Real.exp (-EC.ell p)/ε))/ε
  have bufs:∀q∈U,q∈e.source ∧ l<(e q).1 ∧ Real.exp (-(e q).1)<width ∧ ratio q∈Icc (1/16) 16:=by
    intro q hq
    have h₀:Real.exp (-(e q).1)/ε<16:=hq.2.2
    have h₁:Real.exp (-(e q).1)<16*ε:=(div_lt_iff₀ ep).mp h₀
    exact ⟨hq.1,(uncut hq).2,h₁.trans ew,hq.2.1.le,hq.2.2.le⟩
  obtain ⟨φs,φf,φread⟩:=
    c30rTod5_one_actual_extreme_wall_is_future_in_its_original_global_product_throughout_the_entire_unmodified_open_buffer
      N e l b width et es j Γ Φ P up Es Psm zero fly scaled F K₁ cover inside (1/16) 16 η c m
        (by norm_num) cp.le mp price ε ⟨ep,eη⟩ U Uo bufs Ts₀ Tf₀ EC.ell ellS ellRead w ws dw δ
  have hs:ContMDiffOn CutModel RModel ∞ h U:=by
    have us:U⊆e.source:=fun _ h=>h.1
    exact (ws.contMDiff.comp_contMDiffOn ((Real.contDiff_exp.contMDiff.comp_contMDiffOn (dep.mono us).neg).div_const ε)).div_const ε
  have plateau:∀q∈Rim,h=ᶠ[𝓝 q](fun _=>h q):=by
    intro q hq
    let Z:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/2) 2)
    have zo:IsOpen Z:=c30rTod5_the_true_extreme_ratio_room_is_open_for_every_open_interval e ε _ isOpen_Ioo
    have zq:q∈Z:=by
      refine ⟨hq.1,?_⟩
      change ratio q∈Ioo (1/2:ℝ) 2
      have r':ratio q=1:=r1 q hq
      rw [r']
      norm_num
    filter_upwards [zo.eventually_mem zq] with x hx
    change w (ratio x)/ε=w (ratio q)/ε
    rw [flat _ ⟨hx.2.1.le,hx.2.2.le⟩,flat _ ⟨zq.2.1.le,zq.2.2.le⟩]
  let H₀:=max 0 (B₀+17*(ε/16)^(-(1/2:ℝ)))
  let high:=3*δ/(2*ε)
  let low:=δ/(2*ε)
  have lowP:0<low:=by positivity
  have lowH:low≤high:=(div_le_div_iff_of_pos_right (show 0<2*ε by positivity)).mpr (by linarith only [δp])
  obtain ⟨L,J,Jp,Lc,BL,LU,go⟩:=
    c30rTod5_the_actual_buffered_physical_clock_wall_pays_its_native_old_angle_on_its_constant_center_for_every_later_registered_solution
      N Qe E₀ (fun p=>by rw [matchT p.property];exact Tread p) Ts₀ Tf₀ K V B U Rim Kc Vo Bc Uo KV VB BU RK h hs plateau
      (δ/ε) H₀ high low lowP lowH φ φs φf φread
  have KU:K⊆U:=KV.trans (VB.trans BU)
  have LC:L⊆{q:Q|q∈e.source ∧ l<(e q).1}:=LU.trans uncut
  have KC:K⊆{q:Q|q∈e.source ∧ l<(e q).1}:=KU.trans uncut
  refine ⟨s,J,(le_max_left _ _).trans_lt al,Jp,?_⟩
  filter_upwards [ret L Lc,bound L Lc LC,bound K Kc KC] with n lO hl hk
  intro Page y
  have real(q:Q):ε*ratio q=Real.exp (-(e q).1):=by
    dsimp only [ratio,c30rTod5OldExtremeRatio]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ ep.ne']
  have Lheight:∀q∈L,|f n q|≤H₀:=by
    intro q hq
    have Lr:(1/16:ℝ)<Real.exp (-(e q).1)/ε:=(LU hq).2.1
    have rr:ε/16≤Real.exp (-(e q).1):=by
      have r:1/16*ε<Real.exp (-(e q).1):=(lt_div_iff₀ ep).mp Lr
      linarith only [r]
    have pw: (Real.exp (-(e q).1))^(-(1/2:ℝ))≤(ε/16)^(-(1/2:ℝ)):=
      Real.rpow_le_rpow_of_nonpos (by positivity) rr (by norm_num)
    have pr:=mul_le_mul_of_nonneg_left pw (by norm_num : (0:ℝ)≤17)
    have bb:B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))≤B₀+17*(ε/16)^(-(1/2:ℝ)):=by linarith only [pr]
    exact (hl q hq).trans (bb.trans (le_max_right _ _))
  have Ks(q:Q)(hq:q∈K):|ε*f n q|≤δ/2:=
    small ε ⟨ep,e₁⟩ (ratio q) hq.2 (f n q) (by rw [real q];exact hk q hq)
  have Ktop(q:Q)(hq:q∈K):f n q-h q+δ/ε≤high:=by
    have Kt:ε*f n q≤δ/2:=(abs_le.mp (Ks q hq)).2
    have ht:0≤w (ratio q):=(wb _).1
    apply (le_div_iff₀ (show 0<2*ε by positivity)).mpr
    dsimp only [h]
    have e:(f n q-w (ratio q)/ε+δ/ε)*(2*ε)=2*(ε*f n q-w (ratio q)+δ):=by
      field_simp [ep.ne'] <;> ring
    rw [e]
    linarith only [Kt,ht]
  have edge(q:Q)(hq:q∈K\interior K):f n q-h q+δ/ε≤0:=by
    have t:=neg _ (edges q hq) (ε*f n q) (Ks q hq.1)
    have e:(f n q-h q+δ/ε)*ε=ε*f n q-w (ratio q)+δ:=by dsimp only [h];field_simp [ep.ne'] <;> ring
    by_contra hn
    have p₁:=mul_pos (lt_of_not_ge hn) ep
    rw [e] at p₁
    linarith only [t,δp,p₁]
  have center(q:Q)(hq:q∈Rim):low≤f n q-h q+δ/ε:=by
    apply (div_le_iff₀ (show 0<2*ε by positivity)).mpr
    have h₁:ratio q∈Icc (1/2:ℝ) 2:=by
      have r':ratio q=1:=r1 q hq
      rw [r'];norm_num
    have h₂:=pos _ h₁ (ε*f n q) (Ks q (RK hq))
    have e:(f n q-h q+δ/ε)*(2*ε)=2*(ε*f n q-w (ratio q)+δ):=by dsimp only [h];field_simp [ep.ne'] <;> ring
    rw [e]
    linarith only [h₂]
  exact go q₀ (f n) (O n) Page lO Lheight Ktop edge center _ (allR y).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unmodified_extreme_end_of_the_same_old_sequence_pays_one_whole_original_native_time_rim_beyond_each_depth



namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Consume the already selected charged Gaussian density and its
own corotating fields. Its true physical zero section and
finite-angular comparison cone give the same original cofinal
sequence a fixed whole old rim, without rebuilding any cap. -/
theorem c30rTod5_the_same_chosen_extreme_cap_produces_each_needed_fixed_native_old_rim_for_its_own_cofinal_solution
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(p₀:ℝ)(pp:0<p₀)
    (period:∀y∈c.val,F p₀ y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(n:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up p₀ ch D.P u V n 0)
    (e:OpenPartialHomeomorph Q (ℝ×↥c.val))(l b:ℝ)
    (et:e.target=Ioi b×ˢ(univ:Set ↥c.val))
    (dep:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)
    (EC:C30RTod5ActualDeepEndClock adm {q:Q|q∈e.source ∧ l<(e q).1} (fun q=>(e q).1))
    (write:ℝ→↥c.val→M)
    (zero:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=write s y)
    (q₀:Q)(f:ℕ→Q→ℝ)(O:ℕ→Set Q)
    (ret:∀K:Set Q,IsCompact K→∀ᶠ n in atTop,K⊆O n)
    (B₀:ℝ)
    (bound:∀K:Set Q,IsCompact K→K⊆{q:Q|q∈e.source ∧ l<(e q).1}→
      ∀ᶠ n in atTop,∀q∈K,|f n q|≤B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))):
    letI:=ch
    let j:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • n y)
    (letI:=H.actualOrbitChartedSpace;ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target)→
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ)
      (W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D j write ch A Γ W Φ →
    ∀a:ℝ,∃s J:ℝ,a<s ∧ 1≤J ∧
      ∀ᶠ n in atTop,∀P:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀y:↥c.val,C30RTod5TheActualRetainedOldPageNativeTimeAngle P (e.symm (s,y))≤J:=by
  classical
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro j es A Γ W Φ complete
  obtain ⟨Fr,K,η,m,ηp,mp,cover,price⟩:=
    on_the_already_selected_material_and_angular_writers_of_the_same_actual_old_product_all_frozen_radial_slopes_in_one_interval_leave_its_scaled_genuine_clock_uniformly_timelike_on_every_whole_buffer_at_all_times
      N R c D up p₀ pp ⟨p₀,pp,period⟩ ch u V n model e l write A Γ W Φ complete zero (1/16) 16
      (by norm_num) (by norm_num)
  obtain ⟨_,gs,gp,_,_,invP,_,_,_,_,_,_,inv,_,_,_,comm,wr⟩:=complete
  have ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  let σ:=orientedStationaryTime up 1
  let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);j (Γ a*r) (t-1/r,a)
  have event(s:ℝ)(hs:s>l)(y:↥c.val):(N.product (0,e.symm (s,y))).val=
      j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)):=(zero s hs y).trans (wr s y)
  have z:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=E₀ (Real.exp (-s)) 0 y:=by
    intro s hs y
    rw [event s hs]
    change j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))=
      j (Γ (Φ (y,-Real.log (Real.exp (-s))))*Real.exp (-s))
        (0-1/Real.exp (-s),Φ (y,-Real.log (Real.exp (-s))))
    have r:1/Real.exp (-s)=Real.exp s:=by rw [Real.exp_neg,one_div,inv_inv]
    have gi:Γ (Φ (y,s))=Γ y:=inv s y
    rw [Real.log_exp,neg_neg,gi,r,zero_sub]
  have flight:∃width>0,∀r∈Ioo (0:ℝ) width,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (D.P.eval (σ*t) y):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,δ,dp,fl⟩:=model
    have fly:∀r∈Ioo (0:ℝ) δ,∀y:ℝ×↥c.val,∀s,j r (y.1+s,D.P.eval s y.2)=H.flow.eval (orientedStationaryTime up s) (j r y):=by
      intro r hr y s
      exact (fl r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ y).2.1 s
    obtain ⟨Amax,bound⟩:=(isCompact_range gs.continuous).bddAbove
    let G:=max Amax 0+1
    have Gp:0<G:=by have z:=le_max_right Amax (0:ℝ);dsimp [G];linarith
    refine ⟨δ/G,div_pos dp Gp,?_⟩
    intro x hx t y
    let y₀:=Φ (y,-Real.log x)
    have byΓ:Γ y₀≤G:=((bound ⟨y₀,rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hr:Γ y₀*x∈Ioo (0:ℝ) δ:=
      ⟨mul_pos (gp _) hx.1,(mul_le_mul_of_nonneg_right byΓ hx.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ Gp).mp hx.2)⟩
    have tsg:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
    have raw:=fly (Γ y₀*x) hr (-1/x,y₀) (σ*t)
    change H.flow.eval t (j (Γ y₀*x) (0-1/x,y₀))=j (Γ (Φ (D.P.eval (σ*t) y,-Real.log x))*x) (σ*t-1/x,Φ (D.P.eval (σ*t) y,-Real.log x))
    rw [←comm,invP]
    rw [tsg] at raw
    have vt:(-1:ℝ)/x+σ*t=σ*t-1/x:=by ring
    have vz:(0:ℝ)-1/x=(-1)/x:=by ring
    rw [vz]
    simpa only [Prod.fst,Prod.snd,vt] using raw.symm
  have read:∀i ε t r β,originalChargedScaledCorotatingEvent j i Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (t,r,β))=
      E₀ (ε*r) (t/ε) ((chartAt Ω i).symm β):=by
    intro i ε t r β
    have z:originalLinearPhaseReading (c30rTod5CanonicalTravelSlots.symm (t,r,β))=(t,r,β):=rfl
    unfold originalChargedScaledCorotatingEvent
    rw [z]
  obtain ⟨width,wp,fl⟩:=flight
  exact c30rTod5_the_unmodified_extreme_end_of_the_same_old_sequence_pays_one_whole_original_native_time_rim_beyond_each_depth
    adm N Qe T Tread Ts Tf e l b width wp et es dep EC j Γ Φ D.P up E₀ ps z fl read Fr K cover
    (fun i hi=>(price i hi).2.1) η η m ηp ηp mp (fun i hi=>(price i hi).2.2.2.2) q₀ f O ret B₀ bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_chosen_extreme_cap_produces_each_needed_fixed_native_old_rim_for_its_own_cofinal_solution



namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The genuine old outer height comes from its own moving
harmonic annulus. A fixed compact buffer of that same chart is
eventually wholly inside the original unmodified page and the
proven far height band. No new harmonic end is selected. -/
theorem c30rTod5_the_same_full_harmonic_old_height_and_its_exact_matched_af_clock_pay_all_angles_on_one_fixed_arbitrarily_late_old_rim
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b:ℝ)(source:e.source=eAF.source)
    (read:∀q∈e.source,(e q).1=Real.log ‖k q‖)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (depth:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)
    (q₀:Q)(f:ℕ→Q→ℝ)(O K:ℕ→Set Q)
    (ret:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆O n)
    (inK:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆K n)
    (ε:ℕ→ℝ)(large:Tendsto ε atTop atTop)
    (r₀ H₀:ℝ)(hr:1<r₀)(h₀:0≤H₀)
    (height:∀ᶠ n in atTop,∀q∈K n,q∈e.source→‖k q‖∈Ioo r₀ (2*ε n)→|f n q|≤H₀):
    ∀a:ℝ,∃s J:ℝ,a<s ∧ 1≤J ∧
      ∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀y:Y,C30RTod5TheActualRetainedOldPageNativeTimeAngle V (e.symm (s,y))≤J:=by
  classical
  obtain ⟨l,clk⟩:=c30rTod5_the_same_old_ADM_harmonic_chart_pays_every_later_true_logarithmic_comparison_clock_on_its_own_matched_time
    N T Tread k eAF r rp AF e source read
  let l₀:=max l (Real.log r₀)
  have chart(q:Q)(h:q∈e.source):q∈k.source ∧ r<‖k q‖:=by
    obtain ⟨_,_,_,_,_,p,_,_,_⟩:=AF
    have j:q∈eAF.source:=source ▸ h
    rw [p] at j
    exact j
  refine c30rTod5_a_physically_bounded_original_terminal_pays_one_whole_native_time_rim_for_the_same_old_sequence_beyond_every_given_depth
    N N Qe T Tread Ts Tf e b l₀ H₀ h₀ et depth ?_ q₀ f O ret ?_
  · intro m hm
    obtain ⟨E,_,TM⟩:=clk m ((le_max_left _ _).trans hm)
    exact ⟨E,TM⟩
  · intro L LC Lr
    have KS:L⊆k.source:=fun q hq=>(chart q (Lr hq).1).1
    obtain ⟨b,hb⟩:=(LC.image_of_continuousOn (k.continuousOn.norm.mono KS)).bddAbove
    have eventuallyLarge:∀ᶠ n in atTop,b<ε n:=large.eventually (eventually_gt_atTop b)
    have eventuallyPositive:∀ᶠ n in atTop,0<ε n:=large.eventually (eventually_gt_atTop 0)
    filter_upwards [height,inK L LC,eventuallyLarge,eventuallyPositive] with n ph pin phigh ppos
    intro q hq
    have qr:0<‖k q‖:=rp.trans (chart q (Lr hq).1).2
    have lt:Real.log r₀<Real.log ‖k q‖:=by
      rw [←read q (Lr hq).1]
      exact (le_max_right _ _).trans_lt (Lr hq).2
    exact ph q (pin hq) (Lr hq).1
      ⟨(Real.log_lt_log_iff (zero_lt_one.trans hr) qr).mp lt,
        (hb ⟨q,hq,rfl⟩).trans_lt (phigh.trans (by linarith only [ppos]))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_full_harmonic_old_height_and_its_exact_matched_af_clock_pay_all_angles_on_one_fixed_arbitrarily_late_old_rim



namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The same cap whose true physical barriers furnished the old
heights furnishes a native old rim. Positive gravity uses the
same bounded stationary clock; zero gravity uses its own
already-selected charged material writer and a true scaled wall. -/
theorem c30rTod5_every_actual_chosen_inner_cap_pays_one_whole_original_native_old_time_rim_beyond_each_depth_on_its_same_sequence
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (R:OriginalC30RSignedDegreeSection H)
    (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(i:edgeComponents R.sectionSet)[CompactSpace ↥i.val]
    [Finite (edgeComponents R.sectionSet)]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (e₀:OpenPartialHomeomorph Q (ℝ×↥i.val))
    (Book:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) Book (some i))
    (ch:ChartedSpace Ω ↥i.val)(chEq:ch=U.charted)
    (a s₀ B₀ κ:ℝ)(ac:U.cut≤a)
    (J₀:ℝ→↥i.val→M)
    (zero:∀s>a,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y)
    (matchT:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈U.chart.source→
      a<(U.chart (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val]U.time.t)
    (q₀:Q)(f:ℕ→Q→ℝ)(O K:ℕ→Set Q)
    (ret:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆O n)
    (inK:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆K n)
    (height:∀ᶠ n in atTop,∀q∈K n,q∈U.chart.source→s₀≤(U.chart q).1→
      |f n q|≤(if κ=0 then B₀+17*(Real.exp (-(U.chart q).1))^(-(1/2:ℝ))
         else B₀+5*(Real.exp (-s₀))^(1/2:ℝ))):
    letI:=ch
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X)
      (θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
      adm N Qe R F i D e₀ U.chart J₀ U.time.t a ch κ X phase θ →
    ∀a:ℝ,∃s J:ℝ,a<s ∧ 1≤J ∧
      ∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀y:↥i.val,C30RTod5TheActualRetainedOldPageNativeTimeAngle V (U.chart.symm (s,y))≤J:=by
  classical
  subst ch
  letI:=U.charted
  letI:IsManifold I₂ ∞ ↥i.val:=U.manifold
  letI:=H.actualOrbitChartedSpace
  intro X phase θ own
  let e:=U.chart
  let l:=max a s₀
  let U₀:={q:Q|q∈e.source ∧ l<(e q).1}
  have ea:a≤l:=le_max_left _ _
  have es₀:s₀≤l:=le_max_right _ _
  have sub:U₀⊆{q:Q|q∈e.source ∧ U.cut<(e q).1}:=
    fun _ h=>⟨h.1,(ac.trans ea).trans_lt h.2⟩
  let EC:=U.time.restrictToSamePhysicalDepth (e:=fun q=>(e q).1) sub (fun _ _=>rfl)
  have eq:EqOn T EC.t (c30rTod5ActualPhysicalSaturation adm U₀):=by
    rintro p ⟨p,hp,rfl⟩
    change (adm.product.symm p).2∈U₀ at hp
    rw [c30rTod5_the_two_original_stationary_products_have_the_same_actual_quotient_coordinate] at hp
    exact (matchT p hp.1 (ea.trans_lt hp.2)).eq_of_nhds
  have et:e.target=Ioi U.low×ˢ(univ:Set ↥i.val):=U.target
  have dep:ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source:=
    contMDiff_fst.comp_contMDiffOn U.smooth.1
  have shortened:
      ∀L:Set Q,IsCompact L→L⊆U₀→∀ᶠ n in atTop,∀q∈L,
        |f n q|≤(if κ=0 then B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))
          else B₀+5*(Real.exp (-s₀))^(1/2:ℝ)):=by
    intro L Lc Le
    filter_upwards [height,inK L Lc] with n Hn Ln
    intro q hq
    exact Hn q (Ln hq) (Le hq).1 ((es₀.trans_lt (Le hq).2).le)
  by_cases extreme:κ=0
  · have growth:∀L:Set Q,IsCompact L→L⊆U₀→∀ᶠ n in atTop,∀q∈L,
        |f n q|≤B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)):=by
      simpa only [extreme,if_true] using shortened
    rcases own with ⟨up,p₀,u,V,n,model,pp,period,_,_,h⟩|⟨S₀,b,hc,hb,h⟩|h
    · rcases h with ⟨_,fields⟩|⟨kp,_⟩
      · rw [extreme] at model
        obtain ⟨hm,A,Γ,W,Φ,complete,_,_,_,_,_⟩:=fields
        exact c30rTod5_the_same_chosen_extreme_cap_produces_each_needed_fixed_native_old_rim_for_its_own_cofinal_solution
          adm N Qe T Tread Ts Tf R i D up p₀ pp period U.charted u V n model e l U.low et dep EC J₀
          (fun s hs y=>zero s (ea.trans_lt hs) y) q₀ f O ret B₀ growth U.smooth.2 A Γ W Φ complete
      · exact False.elim (kp.ne' extreme)
    · obtain ⟨_,_,_,kp,_⟩:=h
      exact False.elim (kp.ne' extreme)
    · obtain ⟨_,_,_,kp,_⟩:=h
      exact False.elim (kp.ne' extreme)
  · let H₀:=max 0 (B₀+5*(Real.exp (-s₀))^(1/2:ℝ))
    have bounded:∀L:Set Q,IsCompact L→L⊆U₀→∀ᶠ n in atTop,∀q∈L,|f n q|≤H₀:=by
      intro L Lc Le
      filter_upwards [shortened L Lc Le] with n hn
      intro q hq
      have hk:=hn q hq
      rw [if_neg extreme] at hk
      exact hk.trans (le_max_right _ _)
    apply c30rTod5_a_physically_bounded_original_terminal_pays_one_whole_native_time_rim_for_the_same_old_sequence_beyond_every_given_depth
      adm N Qe T Tread Ts Tf e U.low l H₀ (le_max_left _ _) et dep ?_ q₀ f O ret bounded
    intro m hm
    have subm:{q:Q|q∈e.source ∧ m<(e q).1}⊆U₀:=
      fun _ h=>⟨h.1,hm.trans_lt h.2⟩
    exact ⟨EC.restrictToSamePhysicalDepth subm (fun _ _=>rfl),
      c30rTod5_the_same_original_clock_restricts_to_its_literal_later_fixed_angle_rim_with_the_same_time_function
        EC subm (fun _ _=>rfl) T eq⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_chosen_inner_cap_pays_one_whole_original_native_old_time_rim_beyond_each_depth_on_its_same_sequence
