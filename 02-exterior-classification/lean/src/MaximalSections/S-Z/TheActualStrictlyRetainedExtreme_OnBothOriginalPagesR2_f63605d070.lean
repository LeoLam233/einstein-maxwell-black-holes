import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
import C30RSeatEndsEachActualUnmodifiedExtremePowerWindowOnTheOriginalOrbitHasBothCurvatureSignsAndItsOwnSmoothRegularFourDimensionalSpacetimeReaderInTheNativeOldChartWithItsActualOpenSource
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
open Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0 in
/-- On either truly retained page, the actual charged Gaussian gives the
same positive and negative power tests for every sharp parameter, from the retained
angular cover alone. Unlike
the finite-gravity normalization, its pulled physical metric has no
constant square-factor and the native clock is scaled by the true radius. -/
theorem c30rTod5_the_same_genuine_unchanged_extreme_point_on_either_original_filled_page_pays_its_unscaled_power_frame_from_its_own_retained_cover_alone
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (slopePower slopeSize l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e (some c₀)).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))

 (pc:Continuous (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×↥c₀.val=>P.eval v.1 v.2))
 (es:letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
     let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c₀.val):=e (some c₀)
     ContMDiffOn (RModel.prod PC) CutModel ∞ ee.symm ee.target)
 (retained:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:(↥c₀.val)=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Q₀ s)) (Icc (1/2:ℝ) 1 ×ˢU) slopePower slopeSize d m) (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B)): 
 ∃δ>0,∀(K:Set (C30RBase H))(d:(C30RBase H)→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) (C30RBase H) (Σ i:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val)) i) Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L (Option (edgeComponents R₀.sectionSet))){Spar:Set ℝ}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
 (old:Bool×C30RBase H)(terminal:Σi:Option (edgeComponents R₀.sectionSet),C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)
 (x:K)(page:Bool)(qe:x.val∈(e (some c₀)).source)
 (side:x∈R.side (some c₀))(after:R.hi (some c₀)<d x.val)
 (small:Real.exp (-((e (some c₀)) x.val).1)<δ),
 let C:=A.closedWrittenDoubleCover.repackNative L
 let Z:=book.actualWholePhysicalFill old terminal
 let pt:=actualFillingDoubleIncl (fun q:K=>d q.val) page x
 let k:C30RTod5SignedFillIndex H (Σi:Option (edgeComponents R₀.sectionSet),C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i):=.inl (page,x.val)
 ∃(G:ℝ→Cov2)(f:E→E)(z:E)(r m:ℝ),
    0<r ∧ 0<m ∧ 0<z 1 ∧ (σ=1 ∨ σ= -1) ∧
    r*z 1=Real.exp (-((e (some c₀)) x.val).1) ∧
    pt∈(C.chart k).source ∧ f z=actualAxisRepack.symm (0,C.chart k pt) ∧
    IsUnit (actualChartJacobian f z).det ∧ (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O) ∧
    (∀ᶠ w in 𝓝 z,(r*σ)*(f w) 0=w 0+0 ∧
      Real.exp (-((e (some c₀)) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=r*w 1) ∧
    ∀s∈Spar,s∈Icc (0:ℝ) 1→
      (G s=ᶠ[𝓝 z]fun w=>(actualChartJacobian f w).transpose*Z.actualTensor s k ((actualAxisRepack (f w)).2)*actualChartJacobian f w) ∧
      ActualMaterialPowerSignsAt (G s) r slopeSize slopePower m true z:=by
  classical
  let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c₀.val):=e (some c₀)
  obtain ⟨F₀,δ,m,dp,mp,pay⟩:=
    the_retained_charged_extreme_power_window_on_every_real_old_end_point_and_at_every_time_reads_the_exact_regular_original_spacetime_tensor_and_clock_in_its_own_true_spatial_chart_with_an_actual_open_C_infinity_domain
      N Q₀ ee V Γ Φ P σ l η ηp gpos sign gs pc invP invΦ comm flight event ps es slopeSize slopePower _ _ retained
  refine ⟨δ,dp,?_⟩
  intro K d L A R Spar book old terminal x page qe side after small C Z pt k
  obtain ⟨j,jf,rest⟩:=pay x.val qe (e (some c₀)).source (e (some c₀)).open_source qe 0 small
  let oldY:=((e (some c₀)) x.val).2
  let r:=Real.exp (-((e (some c₀)) x.val).1)
  let a:=c30rTod5CanonicalTravelSlots
  let ap:=chartAt Ω j
  let z:=a.symm (σ*r*0,(1:ℝ),ap (P.eval (σ*0) oldY))
  let t:=fun w:E=>σ*(a w).1/r
  let y:=fun w:E=>P.eval (-(σ*t w)) (ap.symm (a w).2.2)
  let q:=fun w:E=>(e (some c₀)).symm (-Real.log (r*(a w).2.1),y w)
  let X:=originalChargedScaledCorotatingEvent V j Γ Φ r
  let G:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s)
  obtain ⟨pre,tz,rz,_,atq,_,_,_,frame,obs⟩:=rest
  have rp:0<r:=Real.exp_pos _
  have readr:r*z 1=r:=rz
  have e₁:z 1=1:=(mul_right_inj' rp.ne').mp (readr.trans (mul_one r).symm)
  have zp:0<z 1:=e₁.symm ▸ zero_lt_one
  have sg:σ=1∨σ=-1:=by
    have n:(σ-1)*(σ+1)=0:=by nlinarith [sign]
    rcases mul_eq_zero.mp n with a|a
    · left;linarith
    · right;linarith
  have tim:∀ᶠ w in 𝓝 z,(r*σ)*t w=w 0:=by
    filter_upwards with w
    change r*σ*(σ*(w 0)/r)=w 0
    rcases sg with v|v <;> rw [v] <;> field_simp [rp.ne'] <;> ring
  have er:∀ᶠ w in 𝓝 z,q w∈(e (some c₀)).source ∧ (e (some c₀)) (q w)=(-Real.log (r*w 1),y w):=
    obs.mono (fun _ v=>⟨v.1,v.2.2.2.2.1⟩)
  have ev:X=ᶠ[𝓝 z]fun w=>(N.product (t w,q w)).val:=obs.mono (fun _ v=>v.2.2.2.2.2)
  letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
  have ax:q z=x.val:=atq
  let ac:=extChartAt CutModel x.val
  let f:=fun w:E=>actualAxisRepack.symm (t w,ac (q w))
  have xp:x.val∈ac.source:=mem_extChartAt_source _
  have aq:q z∈ac.source:=ax.symm ▸ xp
  have ys:ContMDiffAt STModel STModel ∞ (fun w=>N.product (t w,q w)) z:=by
    apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen _ z).mp
    exact frame.1.1.congr_of_eventuallyEq ev.symm
  have pair:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun w=>(t w,q w)) z:=by
    have v':=N.productInverseSmooth.contMDiffAt.comp z ys
    simpa only [Function.comp_apply,Function.comp_def,Equiv.symm_apply_apply] using v'
  have qc:ContMDiffAt STModel CutModel ∞ q z:=contMDiffAt_snd.comp z pair
  obtain ⟨mem,_,center,_,rd⟩:=book.the_actual_received_point_and_its_whole_neighbourhood_keep_the_unrounded_original_orbit_radius_in_either_unchanged_filled_sheet
    (some c₀) x side after old terminal page x.val (e (some c₀)) q t z r y ax qc.continuousAt rp zp er xp
  obtain ⟨_,ju,metric⟩:=book.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart
    (some c₀) x side after old terminal page x.val X t q z frame.1 ev ax xp
  have fr:=frame.2 x.val aq
  have center₀:f z=actualAxisRepack.symm (0,C.chart k pt):=
    center.trans (congrArg (fun u:ℝ=>actualAxisRepack.symm (u,C.chart k pt)) tz)
  refine ⟨G,f,z,r,m,rp,mp,zp,sg,readr,mem,center₀,ju,fr.1,?_,?_⟩
  · filter_upwards [tim,rd] with w tw rw'
    have readt:(actualAxisRepack (f w)).1=t w:=congrArg Prod.fst (actualAxisRepack.apply_symm_apply _)
    refine ⟨?_,rw'.2.2.2.2.2⟩
    change (r*σ)*(actualAxisRepack (f w)).1=w 0+0
    rw [readt,add_zero]
    exact tw
  · intro s hs ss
    refine ⟨?_,(pre s ss).2⟩
    filter_upwards [metric s hs] with w hw
    have j₂:(actualAxisRepack (f w)).2=ac (q w):=congrArg Prod.snd (actualAxisRepack.apply_symm_apply _)
    change G s w=(actualChartJacobian f w).transpose*Z.actualTensor s k ((actualAxisRepack (f w)).2)*actualChartJacobian f w
    rw [j₂]
    exact hw.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_genuine_unchanged_extreme_point_on_either_original_filled_page_pays_its_unscaled_power_frame_from_its_own_retained_cover_alone
