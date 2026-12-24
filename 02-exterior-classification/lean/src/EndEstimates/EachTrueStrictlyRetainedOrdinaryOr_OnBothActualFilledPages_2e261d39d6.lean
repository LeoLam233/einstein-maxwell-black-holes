import C30RSeatEndsTheGenuinePositiveOrdinaryGaussianPaysTheTwoCurvaturesOfTheActualOldSolverAtEveryRetainedPointOfItsOwnFilledEndDirectlyFromTheChosenMaterialDataR2
import C30RSeatEndsTheTwoGenuineMixedPositiveSectorsPaysTheTwoCurvaturesOfTheActualOldSolverAtEveryRetainedPointOfItsOwnFilledEndDirectlyFromTheChosenMaterialDataR3
open Set Function Filter Topology
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}{I:Type uI}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
open Tod3.StationaryTransform
/-- The scale, coordinate map, event, and curvature margin are chosen before the
sharp parameter. Both signs refer to the actual metric of this same double. -/
def C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand
 {K:Set Q}{d:Q→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}{Spar:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (old:Bool×Q)(terminal:Σ i,Y i){i:I}(e:OpenPartialHomeomorph Q (ℝ×Y i))
 (pt:ActualFillingDouble (fun q:K=>d q.val))(b pwr:ℝ):Prop:=
 let C:=A.closedWrittenDoubleCover.repackNative L
 let Z:=book.actualWholePhysicalFill old terminal
 ∃(k:C30RTod5SignedFillIndex H (Σ i,Y i))(f:E→E)(z:E)(r σ m:ℝ)(written:ℝ→Cov2),
   0<r ∧ 0<m ∧ 0<z 1 ∧ (σ=1 ∨ σ= -1) ∧ r*z 1=Real.exp (-(e pt.val.2.val).1) ∧
   pt∈(C.chart k).source ∧ f z=actualAxisRepack.symm (0,C.chart k pt) ∧
   IsUnit (actualChartJacobian f z).det ∧ (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O) ∧
   (∀ᶠ w in 𝓝 z,σ*(f w) 0=w 0 ∧ Real.exp (-(e ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=r*w 1) ∧
   ∀s∈Spar,s∈Icc (0:ℝ) 1→
    (written s=ᶠ[𝓝 z]fun w=>r⁻¹^2 • ((actualChartJacobian f w).transpose*Z.actualTensor s k (actualAxisRepack (f w)).2*actualChartJacobian f w)) ∧
    ActualMaterialPowerSignsAt (written s) r b pwr m false z

private theorem payOneActualInstalledUncutFrameForEveryParameter6
 {K:Set Q}{d:Q→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}{Spar:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (old:Bool×Q)(terminal:Σ i,Y i)(i:I)(e:OpenPartialHomeomorph Q (ℝ×Y i)) (x:K)(page:Bool)
 (side:x∈R.side i)(after:R.hi i<d x.val)
 (X:E→M)(t:E→ℝ)(q:E→Q)(z:E)(v:E→Y i)(written:ℝ→Cov2)
 (r σ m b pwr:ℝ)(rp:0<r)(mp:0<m)(zp:0<z 1)(sg:σ=1∨σ= -1)
 (centerR:r*z 1=Real.exp (-(e x.val).1))
 (frame:OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe X t q z r written)
 (event:X=ᶠ[𝓝 z]fun w=>(N.product (t w,q w)).val)(atx:q z=x.val)
 (read:∀ᶠ w in 𝓝 z,q w∈e.source ∧ e (q w)=(-Real.log (r*w 1),v w))
 (zero:t z=0)(time:∀ᶠ w in 𝓝 z,σ*t w=w 0)
 (power:∀s∈Icc (0:ℝ) 1,ActualMaterialPowerSignsAt (written s) r b pwr m false z):
  C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand book old terminal e
    (actualFillingDoubleIncl (fun y:K=>d y.val) page x) b pwr:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  let C:=A.closedWrittenDoubleCover.repackNative L
  let k:C30RTod5SignedFillIndex H (Σ i,Y i):=.inl (page,x.val)
  let pt:=actualFillingDoubleIncl (fun y:K=>d y.val) page x
  let a:=extChartAt CutModel x.val
  let F:=fun w:E=>actualAxisRepack.symm (t w,a (q w))
  have ax:x.val∈a.source:=mem_extChartAt_source _
  have aq:q z∈a.source:=by rw [atx];exact ax
  have ys:ContMDiffAt STModel STModel ∞ (fun w=>N.product (t w,q w)) z:=by
    apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen _ z).mp
    exact frame.1.1.congr_of_eventuallyEq event.symm
  have pair:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun w=>(t w,q w)) z:=by
    have v':=N.productInverseSmooth.contMDiffAt.comp z ys
    simpa only [Function.comp_apply,Function.comp_def,Equiv.symm_apply_apply] using v'
  have qc:ContMDiffAt STModel CutModel ∞ q z:=contMDiffAt_snd.comp z pair
  obtain ⟨native,_,ctr,_,rd⟩:=book.the_actual_received_point_and_its_whole_neighbourhood_keep_the_unrounded_original_orbit_radius_in_either_unchanged_filled_sheet
    i x side after old terminal page x.val e q t z r v atx qc.continuousAt rp zp read ax
  obtain ⟨_,ju,metric⟩:=book.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart
    i x side after old terminal page x.val X t q z frame.1 event atx ax
  have inf:=frame.2 x.val aq
  refine ⟨k,F,z,r,σ,m,written,rp,mp,zp,sg,centerR,native,
    ctr.trans (congrArg (fun u:ℝ=>actualAxisRepack.symm (u,C.chart k pt)) zero),ju,inf.1,?_,?_⟩
  · filter_upwards [time,rd] with w hw rr
    refine ⟨?_,rr.2.2.2.2.2⟩
    have rt:(actualAxisRepack (F w)).1=t w:=congrArg Prod.fst (actualAxisRepack.apply_symm_apply _)
    change σ*(actualAxisRepack (F w)).1=w 0
    rw [rt];exact hw
  · intro s sm ss
    refine ⟨?_,power s ss⟩
    have zz:=inf.2.2.2.2.2.2 s
    filter_upwards [zz,metric s sm] with w hw mm
    change written s w=r⁻¹^2 • ((actualChartJacobian F w).transpose*(book.actualWholePhysicalFill old terminal).actualTensor s k (actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).2*actualChartJacobian F w)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hw.symm.trans ((congrArg (fun g:Matrix Ix4 Ix4 ℝ=>r⁻¹^2 • g) mm).symm)

theorem c30rTod6_each_actual_strictly_retained_ordinary_Gaussian_point_has_its_own_genuine_signed_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 [ChartedSpace Ω (Y i)] (J₀:ℝ→ℝ×Y i→M)(κ σ l η:ℝ)(P:StationaryFlow (Y i))
 (T₀:ℝ)(B:∀m:Y i,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y i→ℝ×ℝ×ℝ)
 (sc:Y i→Ω→Bil)(velocity:Y i→Ω→Ω) (b pwr:ℝ)

 (kp:0<κ)(σg:σ^2=1)(ηflight:ℝ)(ep:0<ηflight)
 (pc:Continuous (fun u:ℝ×(Y i)=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) ηflight,∀v:ℝ×(Y i),∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (room:Y i→Set Ω):
 let angles:=fun k:Y i=>chartAt Ω k
 let domains:Y i→Set E:=fun k:Y i=>(B k).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U b pwr originalClosedPowerAxisWindow
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U originalClosedPowerAxisWindow
 let raw:=fun (k:Y i)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ)
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet angles (fun k=>(θ i k).source) room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) U b pwr originalClosedPowerAxisWindow) (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→

 ∃δ>0,∀(K:Set Q)(d:Q→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L I){Spar:Set ℝ}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (oldDefault:Bool×Q)(terminal:Σ i,Y i)(x:K)(page:Bool)(qe:x.val∈(e i).source)
 (side:x∈R.side i)(after:R.hi i<d x.val)
 (small:Real.exp (-((e i) x.val).1)<δ),
 C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand book oldDefault terminal (e i)
   (actualFillingDoubleIncl (fun y:K=>d y.val) page x) b pwr:=by
 classical
 intro angles domains P₀ J₁ raw recv
 obtain ⟨cover,_⟩:=c30r_the_same_joint_ordinary_Gaussian_receiving_cover_directly_pays_both_actual_power_curvatures_at_every_retained_and_every_installed_point_and_the_physical_metric_jet_on_its_true_closed_transition N Qe e θ i J₀ κ σ l η P T₀ B γ tr sc velocity b pwr kp σg ηflight ep pc flight event room recv

 obtain ⟨F₀,δ,m,dp,mp,pay⟩:=cover
 refine ⟨δ,dp,?_⟩
 intro K d L A R Spar book old terminal x page qe side after small

 obtain ⟨k,kf,rest⟩:=pay x.val qe (e i).source (e i).open_source qe 0 small

 let r:=Real.exp (-((e i) x.val).1)
 let z:=originalClosedPowerAxisPoint 1
 let σ₀:=σ
 let qy:=((e i) x.val).2
 let a:=chartAt Ω k
 let cen:=a qy
 let foot:=fun w:E=>cen+r • (axisRead 2 w,axisRead 3 w)
 let lbl:=fun w:E=>P.eval (-axisRead 0 w) (a.symm (foot w))
 let readQ:=fun w:E=>(e i).symm (-Real.log (r*axisRead 1 w),lbl w)
 let t:=fun w:E=>0+σ₀*axisRead 0 w
 let sh:=actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ
 let src:=fun w:E=>c30rTod5LiftArmScreen cen+r • sh w
 let X₀:E→M:=(H.flow.eval 0)∘(actualArmSpacetimeRead J₀ κ k∘src)
 let written:=fun s=>raw k s r cen
 have obs:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 (1:ℝ))
 have rz:z 1=1:=obs.2.1
 have zt:z 0=0:=obs.1
 have rp:0<r:=Real.exp_pos _
 have signs:σ₀=1∨σ₀=-1:=by
   have n:(σ-1)*(σ+1)=0:=by nlinarith [σg]
   change σ=1∨σ=-1
   rcases mul_eq_zero.mp n with v|v
   · left;linarith
   · right;linarith
 obtain ⟨pre,frame,atx,_,_,visit⟩:=rest
 have fr:OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe X₀ t readQ z r written:=frame
 have zt':t z=0:=by change 0+σ₀*z 0=0;simp [zt]
 have time:∀ᶠ w in 𝓝 z,σ₀*t w=w 0:=by
   filter_upwards with w
   change σ₀*(0+σ₀*w 0)=w 0
   rcases signs with s|s <;> simp [s]
 have ev:X₀=ᶠ[𝓝 z]fun w=>(N.product (t w,readQ w)).val:=visit.mono (fun _ ok=>ok.2.2.2.symm)
 have er:∀ᶠ w in 𝓝 z,readQ w∈(e i).source ∧ (e i) (readQ w)=(-Real.log (r*w 1),lbl w):=visit.mono (fun _ ok=>⟨ok.2.1,ok.2.2.1⟩)
 exact payOneActualInstalledUncutFrameForEveryParameter6 book old terminal i (e i) x page side after X₀ t readQ z lbl written r σ₀ m b pwr rp mp (by rw [rz];norm_num) signs (by rw [rz,mul_one]) fr ev atx er zt' time (fun s ss=>(pre s ss).2)

theorem c30rTod6_each_actual_strictly_retained_point_of_both_mixed_types_has_one_original_two_axis_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 {Z:Type*}[TopologicalSpace Z](mark:Y i≃ₜ Z)[ChartedSpace Ω (Y i)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y i))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ) (b pwr:ℝ)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)

 (pc:Continuous (fun u:ℝ×(Y i)=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (room:Y i→Set Ω):
 let angles:=fun k:Y i=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let domains:Y i→Set E:=fun k:Y i=>(B (mark k)).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U b pwr originalClosedPowerAxisWindow γ
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U originalClosedPowerAxisWindow γ
 let raw:=fun (k:Y i)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (B (mark k)).X Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape 1 1 κ)
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet angles (fun k=>(θ i k).source) room domains 1 1 κ η l (fun k U=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) U b pwr originalClosedPowerAxisWindow) (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→

 ∃δ>0,∀(K:Set Q)(d:Q→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L I){Spar:Set ℝ}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (oldDefault:Bool×Q)(terminal:Σ i,Y i)(x:K)(page:Bool)(qe:x.val∈(e i).source)
 (side:x∈R.side i)(after:R.hi i<d x.val)
 (small:Real.exp (-((e i) x.val).1)<δ),
 C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand book oldDefault terminal (e i)
   (actualFillingDoubleIncl (fun y:K=>d y.val) page x) b pwr:=by
 classical
 intro angles domains P₀ J₁ raw recv
 obtain ⟨cover,_⟩:=c30r_the_same_joint_double_normal_receiving_cover_directly_pays_both_actual_power_curvatures_at_every_retained_and_every_installed_point_and_the_physical_metric_jet_on_its_true_closed_transition N Qe e θ i mark G κ η l P Fp B trace b pwr γ pc flight event room recv

 obtain ⟨F₀,δ,m,dp,mp,pay⟩:=cover
 refine ⟨δ,dp,?_⟩
 intro K d L A R Spar book old terminal x page qe side after small

 obtain ⟨k,kf,rest⟩:=pay x.val qe (e i).source (e i).open_source qe 0 small

 let r:=Real.exp (-((e i) x.val).1)
 let z:=originalClosedPowerAxisPoint 1
 let σ₀:=(1:ℝ)
 let qy:=((e i) x.val).2
 let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let cen:=a qy
 let foot:=fun w:E=>cen+r • (axisRead 2 w,axisRead 3 w)
 let lbl:=fun w:E=>P.eval (-axisRead 0 w) (a.symm (foot w))
 let readQ:=fun w:E=>(e i).symm (-Real.log (r*axisRead 1 w),lbl w)
 let t:=fun w:E=>0+axisRead 0 w
 let sh:=actualTwoRatioRindlerShape 1 1 κ
 let src:=fun w:E=>c30rTod5LiftArmScreen cen+r • sh w
 let X₀:E→M:=(H.flow.eval 0)∘((B (mark k)).X∘src)
 let written:=fun s=>raw k s r cen
 have obs:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 (1:ℝ))
 have rz:z 1=1:=obs.2.1
 have zt:z 0=0:=obs.1
 have rp:0<r:=Real.exp_pos _
 have signs:σ₀=1∨σ₀=-1:=Or.inl rfl
 obtain ⟨pre,frame,atx,_,_,visit⟩:=rest
 have fr:OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe X₀ t readQ z r written:=frame
 have zt':t z=0:=by change 0+z 0=0;simp [zt]
 have time:∀ᶠ w in 𝓝 z,σ₀*t w=w 0:=by
   filter_upwards with w
   change σ₀*(0+w 0)=w 0
   simp [σ₀]
 have ev:X₀=ᶠ[𝓝 z]fun w=>(N.product (t w,readQ w)).val:=visit.mono (fun _ ok=>ok.2.2.2.symm)
 have er:∀ᶠ w in 𝓝 z,readQ w∈(e i).source ∧ (e i) (readQ w)=(-Real.log (r*w 1),lbl w):=visit.mono (fun _ ok=>⟨ok.2.1,ok.2.2.1⟩)
 exact payOneActualInstalledUncutFrameForEveryParameter6 book old terminal i (e i) x page side after X₀ t readQ z lbl written r σ₀ m b pwr rp mp (by rw [rz];norm_num) signs (by rw [rz,mul_one]) fr ev atx er zt' time (fun s ss=>(pre s ss).2)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_actual_strictly_retained_ordinary_Gaussian_point_has_its_own_genuine_signed_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_actual_strictly_retained_point_of_both_mixed_types_has_one_original_two_axis_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band
