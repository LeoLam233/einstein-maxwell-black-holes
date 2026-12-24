import C30RSeatEndsTheActualOrdinaryPositiveGaussianWedgeGivesEveryPointOnEitherClosedEdgeAndTheEntireInstalledTransitionBothStrictPowerCurvaturesInTheSameOriginalSolverChartR3
import C30RSeatEndsTheActualMixedDoubleNormalWedgeGivesEveryPointOnEitherClosedEdgeAndTheEntireInstalledTransitionBothStrictPowerCurvaturesInTheSameOriginalSolverChartR3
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
/-- This is the actual closed-switch normalized metric (not the original matrix at s=1).
The angular index of its physical limiting tensor is the index of its actual cap chart. -/
def C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit
 {K:Set Q}{d:Q→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}{Spar:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (old:Bool×Q)(terminal:Σ i,Y i){i:I}(e:OpenPartialHomeomorph Q (ℝ×Y i))
 (pt:ActualFillingDouble (fun q:K=>d q.val))(ss ε b pwr m M₀:ℝ)
 (model:Y i→Ω→Cov2):Prop:=
 let C:=A.closedWrittenDoubleCover.repackNative L
 let Z:=book.actualWholePhysicalFill old terminal
 ∃(k:Y i)(center:Ω)(f:E→E)(z:E)(σ:ℝ)(G:Cov2),
   let n:C30RTod5SignedFillIndex H (Σ i,Y i):=.inr ⟨i,k⟩
   0<ε ∧ 0<z 1 ∧ (σ=1 ∨ σ= -1) ∧ ε*z 1=Real.exp (-(e pt.val.2.val).1) ∧
   pt∈(C.chart n).source ∧ f z=actualAxisRepack.symm (0,C.chart n pt) ∧
   IsUnit (actualChartJacobian f z).det ∧ (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O) ∧
   (∀ᶠ w in 𝓝 z,σ*(f w) 0=w 0 ∧ Real.exp (-(e ((C.chart n).symm (actualAxisRepack (f w)).2).val.2.val).1)=ε*w 1) ∧
   (G=ᶠ[𝓝 z]fun w=>ε⁻¹^2 • ((actualChartJacobian f w).transpose*Z.actualTensor ss n (actualAxisRepack (f w)).2*actualChartJacobian f w)) ∧
   ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet (model k center) z‖≤M₀*ε ∧
   ActualMaterialPowerSignsAt G ε b pwr m false z

private theorem originalPositiveSwitchChartKeepsItsOwnMetricGermAndRadius6
 {K:Set Q}{d:Q→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}{Spar:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (ss:ℝ)(sm:ss∈Spar)(old localOld anchor:Bool×Q)(term j:Σ i,Y i)
 {Ang:Type*}[TopologicalSpace Ang](e:OpenPartialHomeomorph Q (ℝ×Ang))
 (pt:ActualFillingDouble (fun q:K=>d q.val))(hit:pt∈R.physicalRoom (.switch j anchor))
 (F:E→E)(spatial:E→SpaceModel)(sp:∀w,(actualAxisRepack (F w)).2=spatial w)(z:E)(ε σ:ℝ)
 (ep:0<ε)(zp:0<z 1)(cont:ContinuousAt spatial z):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let n:C30RTod5SignedFillIndex H (Σ i,Y i):=.inr j
 let pts:=fun w=>(C.chart n).symm (spatial w)
 let J:=actualChartJacobian F
 let G:=fun w:E=>ε⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld j).actualTensor ss n (C.chart n (pts w))*J w)
 ∀(label:E→Ang),pts z=pt→(F z) 0=0→
   (∀ᶠ w in 𝓝 z,pts w∈(C.chart n).source ∧ (C.chart n) (pts w)=spatial w ∧
                       e (pts w).val.2.val=(-Real.log (ε*w 1),label w))→
   (∀ᶠ w in 𝓝 z,σ*(F w) 0=w 0)→
   pt∈(C.chart n).source ∧ F z=actualAxisRepack.symm (0,C.chart n pt) ∧
   (∀ᶠ w in 𝓝 z,σ*(F w) 0=w 0 ∧ Real.exp (-(e ((C.chart n).symm (actualAxisRepack (F w)).2).val.2.val).1)=ε*w 1) ∧
   (G=ᶠ[𝓝 z]fun w=>ε⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill old term).actualTensor ss n (actualAxisRepack (F w)).2*J w)):=by
 intro C n pts J G label center t0 germ time
 have atz:=germ.self_of_nhds
 have pp:pt∈(C.chart n).source:=center ▸ atz.1
 have base:C.chart n pt=spatial z:=by rw [←center];exact atz.2.1
 have fz:F z=actualAxisRepack.symm (0,C.chart n pt):=by
   apply actualAxisRepack.injective
   rw [ContinuousLinearEquiv.apply_symm_apply]
   exact Prod.ext t0 ((sp z).trans base.symm)
 let U:Set SpaceModel:=(C.chart n) '' R.physicalRoom (.switch j anchor)
 have op:IsOpen U:=(C.chart n).isOpen_image_of_subset_source (R.physicalRoom_open (.switch j anchor))
   (fun _ h=>R.physicalRoom_home (.switch j anchor) h)
 have visits:∀ᶠ w in 𝓝 z, spatial w∈U:=cont (op.mem_nhds (show spatial z∈U from ⟨pt,hit,base⟩))
 have wz:∀ᶠ w:E in 𝓝 z,0<w 1:=(axisRead (1:Ix4)).continuous.continuousAt.eventually (Ioi_mem_nhds zp)
 refine ⟨pp,fz,?_,?_⟩
 · filter_upwards [time,germ,wz] with w tw g pos
   refine ⟨tw,?_⟩
   rw [sp w]
   change Real.exp (-(e (pts w).val.2.val).1)=ε*w 1
   rw [g.2.2,neg_neg,Real.exp_log (mul_pos ep pos)]
 · filter_upwards [visits,germ] with w room g
   obtain ⟨y,hy,atY⟩:=room
   have xx:pts w=y:=by
     dsimp only [pts];rw [←atY,(C.chart n).left_inv (R.physicalRoom_home (.switch j anchor) hy)]
   have inside:pts w∈R.physicalRoom (.switch j anchor):=xx.symm ▸ hy
   have a:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points localOld j j anchor ss sm (pts w) inside
   have b:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points old term j anchor ss sm (pts w) inside
   change ε⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld j).actualTensor ss n (C.chart n (pts w))*J w)=_
   rw [a.trans b.symm,g.2.1,sp w]

theorem c30rTod6_the_actual_ordinary_gaussian_closed_transitions_of_the_same_positive_parameter_double_keep_the_true_original_metric_limit_and_both_power_prices_at_every_angle (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 [ChartedSpace Ω (Y i)] (J₀:ℝ→ℝ×Y i→M)(κ σ l η:ℝ)(P:StationaryFlow (Y i))
 (T₀:ℝ)(B:∀m:Y i,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y i→ℝ×ℝ×ℝ)
 (sc:Y i→Ω→Bil)(velocity:Y i→Ω→Ω) (b pwr:ℝ)
 [IsManifold PC ∞ (Y i)] (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (σsigned:σ=1∨σ=-1)
 (room:Y i→Set Ω):
 let angles:=fun k:Y i=>chartAt Ω k
 let domains:Y i→Set E:=fun k:Y i=>(B k).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U b pwr originalClosedPowerAxisWindow
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U originalClosedPowerAxisWindow
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains angles (fun k=>(θ i k).source) room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→
 ∃δ>0,∃m₀>0,∃B₀≥0,
 ∀ (c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,Y i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
(p₀:Q)(page:Bool)(g:ℝ)(gp:0<g)(shape:∀s,(p i) s=g*(Real.exp (-s)-Real.exp (-(c i))))
(T s:ℝ) (R:C30RTod5ActualSameTruncationShellRoster A L I)(labels:R.label=Sigma.fst){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)(sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (kind:F.kind i=.nondegenerate)(unitG:F.gapUnits i=g)(unitT:F.timeUnits i=1)
 (grav:F.κ i=κ)(scale:F.scale i=c30rTod5OriginalRatioScale false (c i))
 (low:R.lo i=g*c30rTod5OriginalRatioScale false (c i)/4)(high:R.hi i=3*g*c30rTod5OriginalRatioScale false (c i)/4)

 (θf:∀t:Y i,ContMDiffOn PC PC ∞ (θ i t) (θ i t).source)(θb:∀t:Y i,ContMDiffOn PC PC ∞ (θ i t).symm (θ i t).target)
 (seed:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀y∈z₀.source,O.Γ j (1,z₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,z₀ y) v w=γ y (mfderiv PC PC z₀.symm (z₀ y) v) (mfderiv PC PC z₀.symm (z₀ y) w)) ∧ O.Y j (1,z₀ y)=σ • deriv (fun t:ℝ=>z₀ (P.eval t y)) 0)
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)
 (par:s∈Icc (0:ℝ) 1)
 (t₀:Y i)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (live:point∈R.physicalRoom (.switch ⟨i,t₀⟩ (page,p₀))),
 R.lo i≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi i→c30rTod5OriginalRatioScale false (c i)<δ→

 T=0→∀ (oldDefault:Bool×Q)(terminal:Σ i,Y i),
 let Xlim:=fun (k:Y i)(center:Ω)=>
  let v:=velocity k
  let scr:=sc k
  let trθ:=fun m:Ω=>tr ((chartAt Ω k).symm m)
  let h₀:=fun (l:ℝ)(m:Ω)=>let t:=trθ m;actualAngularCapCanonicalFactor l (scr m (v m) (v m)) t.1 t.2.1 t.2.2
  let h₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (v m) (actualAngularCapJitter l)
  let ax:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>h₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+h₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
  actualMeasuredRindlerCapInItsMovingAngularRatio ax (actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ) center (c30rTod5OriginalRatioScale false (c i)) s
 C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit book oldDefault terminal (e i) point s (c30rTod5OriginalRatioScale false (c i)) b pwr m₀ B₀ Xlim:=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:T2Space Q:=H.actualOutsideOrbitT2
 intro angles domains P₀ J₁ uniform
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain e θ i angles room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M) uniform
 refine ⟨δ,dp,m₀,mp,B₀,bp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high θf θb seed changeCap par t₀ point live xl xh late tZero oldDefault terminal Xlim
 subst T
 let T:ℝ:=0
 have lo:R.lo i=g*(c30rTod5OriginalRatioScale false (c i)/4):=low.trans (by ring)
 have hi:R.hi i=g*(3*c30rTod5OriginalRatioScale false (c i)/4):=high.trans (by ring)
 obtain ⟨k₀,kf,eq,angle,inside,sw,xx,loξ,hiξ,_,_,domain,rp,m,rj,M₀,dε,mm,jε,MB,⟨hp,pow⟩,⟨hj,jet⟩⟩:=pay c p D L A dom read R labels t₀ (page,p₀) g gp point live lo hi xl xh late
 let j:Σ i,Y i:=⟨i,k₀⟩
 let k:=k₀
 let scr:=sc k₀
 let V₀:=velocity k₀
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let ξ:=(L.symm (C.chart (.inr j) point)).1
 let label:=(θ j.1 j.2).symm (L.symm (C.chart (.inr j) point)).2
 let ang:=chartAt Ω k
 let center:=ang label
 let r₀:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let side:ℝ:=if ξ<0 then -1 else 1
 let z:=originalClosedPowerAxisPoint (r₀/ε)
 let μ:=Real.sqrt (κ/2)
 let r:=fun w:E=>ε*(axisRead 1 w)
 let t:=axisRead (0:Ix4)
 let a:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) ((chartAt Ω k).symm (a w))
 let signedZ:=fun w:E=>L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w))
 let q:=fun w:E=>((C.chart (.inr j)).symm (signedZ w)).val.2.val
 let x:=fun w:E=>c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ w
 let a₀:=chartAt Ω k
 let θ₀:=θ j.1 j.2
 let h:=actualOrdinaryOrientedRatioInverse L side g ε T σ center P a₀ θ₀
 let raw:=fun v:E=>c30rTod5RawFromOneActualOriginalHome N Qe C (.inr j) page p₀ s (actualAxisRepack v).2
 let win:=book.physicalRoomBook (page,p₀) j
 let W:=win.physicalFilling
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,Y i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let cap:=fun w:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack w).2
 let H₀:=fun (l:ℝ)(m:Ω)=>let t:=tr (a₀.symm m);actualAngularCapCanonicalFactor l (scr m (V₀ m) (V₀ m)) t.1 t.2.1 t.2.2
 let H₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (V₀ m) (actualAngularCapJitter l)
 let C₀:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>H₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+H₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
 let old₀:=actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen center) (actualTwoRatioRindlerShape μ μ⁻¹ κ)
 let cap₀:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape μ μ⁻¹ κ) center ε s
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b pwr a (w 1) else 0
 let aPow:=ε^pwr
 have rlabel:R.label j=i:=congrFun labels j
 have result:=every_real_point_of_a_registered_ordinary_active_physical_band_pays_both_barriers_and_the_full_first_jet_in_the_actual_original_graph_coordinates N Qe e θ j k J₀ κ σ l η P T₀ B γ tr scr V₀ ((angles k₀) '' K k₀) b pwr hp hj rp m rj M₀ δ pow jet domain c p D L A dom read native p₀ page g gp shape T s R O F sS book installed (rlabel.symm ▸ kind) (rlabel.symm ▸ unitG) (rlabel.symm ▸ unitT) (rlabel.symm ▸ grav) (rlabel.symm ▸ scale) (rlabel.symm ▸ low) (rlabel.symm ▸ high) point sw (θf k₀) (θb k₀) (seed k₀) (changeCap k₀) par loξ hiξ angle inside late dε jε
 obtain ⟨spt,coord,price,det,pp,pm,curv₁,curv₂,dif,inv,one,all⟩:=result
 have ep:0≤ε:=by change 0≤4*Real.exp (-(c i));positivity
 have amp:0≤aPow:=Real.rpow_nonneg ep _
 have v:m₀*aPow≤m*aPow:=mul_le_mul_of_nonneg_right mm amp
 have upper:chartVectorDivergence active (stationaryGraphNormalCoord active (slope aPow)) z≤ -(m*aPow):=by simpa only [neg_mul] using curv₁
 have shell:=every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark e c p θ D L A dom read R j (page,p₀) g gp shape point sw ang P loξ hiξ angle
 obtain ⟨hz,sg,ztime,rz,band,rplus,_,realangle,_,toOld,_,_,tg,_,_,_⟩:=shell
 have slots(w:E):(actualAxisRepack (h w)).1=T+σ*(axisRead 0 w) ∧ (actualAxisRepack (h w)).2=signedZ w:=by
   change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_ ∧ (actualAxisRepack (actualAxisRepack.symm (_, _))).2=_
   simp only [ContinuousLinearEquiv.apply_symm_apply];exact ⟨rfl,rfl⟩
 have cz:ContinuousAt signedZ z:=by
   have eq:(fun w:E=>(actualAxisRepack (h w)).2)=signedZ:=funext fun w=>(slots w).2
   rw [←eq]
   exact (actualAxisRepack.continuous.continuousAt.comp (f:=h) dif.continuousAt).snd
 have rr(w:E):(L.symm (signedZ w)).1=side*g*ε*(axisRead 1 w-1/4):=by
   change (L.symm (L (_, _))).1=_
   rw [L.symm_apply_apply]
 have ratio:axisRead 1 z∈Icc (1/2:ℝ) 1:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.1
 have germ:=each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ e c p θ D L A dom read j g gp shape side sg signedZ z cz tg ratio rr

 have epspos:0<ε:=by change 0<4*Real.exp (-(c i));positivity
 have window:0<z 1:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ratio.1
 let σ₀:=σ
 have sign0:σ₀=1∨σ₀=-1:=σsigned
 have fOpen:∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ h O:=by
   have hh:=c30r_all_nondegenerate_boost_receivers_of_the_actual_installed_end_have_a_single_open_smooth_material_rechart_for_either_clock_orientation L P Ps ang (θ i k₀) (contMDiffOn_chart_symm (I:=PC)) (θf k₀) side g ε T σ₀ center z realangle toOld
   exact hh.1
 have trueR:ε*z 1=Real.exp (-((e i) point.val.2.val).1):=by
   rw [coord,neg_neg,Real.exp_log rplus]
   exact rz
 have pressure:ActualMaterialPowerSignsAt active ε b pwr m₀ false z:=⟨pp,pm,upper.trans (neg_le_neg v),v.trans curv₂⟩
 have t0:(h z) 0=0:=by
   change (actualAxisRepack (h z)).1=0
   rw [(slots z).1,ztime]
   simp [T]
 have trd:∀ᶠ w in 𝓝 z,σ₀*(h w) 0=w 0:=by
   filter_upwards with w
   change σ₀*(actualAxisRepack (h w)).1=w 0
   rw [(slots w).1]
   change σ*(0+σ*w 0)=w 0
   rcases σsigned with sq|sq <;> simp [sq]
 have er:∀ᶠ w in 𝓝 z,pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=signedZ w ∧
    (e i) (pts w).val.2.val=(-Real.log (ε*w 1),(θ i k₀).symm (L.symm (signedZ w)).2):=
   germ.mono (fun _ v=>⟨v.1,v.2.1,v.2.2.2.2.2⟩)
 have facts:=originalPositiveSwitchChartKeepsItsOwnMetricGermAndRadius6 book s sS oldDefault (page,p₀) (page,p₀) terminal j (e i) point sw h signedZ (fun w=>(slots w).2) z ε σ₀ epspos window cz _ spt t0 er trd
 obtain ⟨home,centered,rows,metric⟩:=facts
 refine ⟨k₀,center,h,z,σ₀,active,epspos,window,sign0,trueR,home,centered,inv,fOpen,rows,metric,?_,pressure⟩
 exact price.trans (mul_le_mul_of_nonneg_right MB epspos.le)

theorem c30rTod6_both_mixed_original_positive_ends_of_the_same_installed_parameter_double_keep_their_actual_moving_metric_limit_and_both_power_prices_on_the_closed_shoulders (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 {Z:Type*}[TopologicalSpace Z](mark:Y i≃ₜ Z)[ChartedSpace Ω (Y i)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y i))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ) (b pwr:ℝ)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)
 [IsManifold PC ∞ (Y i)] (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (angleInv:∀k:Y i,let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ;ContMDiffOn PC PC ∞ a.symm a.target)
 (θs:∀y:Y i,ContMDiffOn PC PC ∞ (θ i y) (θ i y).source)
 (room:Y i→Set Ω):
 let angles:=fun k:Y i=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let domains:Y i→Set E:=fun k:Y i=>(B (mark k)).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U b pwr originalClosedPowerAxisWindow γ
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U originalClosedPowerAxisWindow γ
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains angles (fun k=>(θ i k).source) room domains 1 1 κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→
 ∃δ>0,∃m₀>0,∃B₀≥0,
 ∀ (c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,Y i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (p₀:Q)(page:Bool)(g:ℝ)(gp:0<g)(shape:∀s,(p i) s=g*(Real.exp (-s)-Real.exp (-(c i))))
 (T s:ℝ) 
 (R:C30RTod5ActualSameTruncationShellRoster A L I)(labels:R.label=Sigma.fst){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar) (sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (kind:F.kind i=.nondegenerate)(unitG:F.gapUnits i=g)(unitT:F.timeUnits i=1)
 (grav:F.κ i=κ)(scale:F.scale i=c30rTod5OriginalRatioScale false (c i))
 (low:R.lo i=g*c30rTod5OriginalRatioScale false (c i)/4)(high:R.hi i=3*g*c30rTod5OriginalRatioScale false (c i)/4)

 (seed:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀y∈z₀.source,O.Γ j (1,z₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,z₀ y) v w=γ y (mfderiv PC PC z₀.symm (z₀ y) v) (mfderiv PC PC z₀.symm (z₀ y) w)) ∧ O.Y j (1,z₀ y)=deriv (fun t:ℝ=>z₀ (P.eval t y)) 0)
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=trace (mark (z₀.symm q))
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)
 (par:s∈Icc (0:ℝ) 1)
 (t₀:Y i)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (live:point∈R.physicalRoom (.switch ⟨i,t₀⟩ (page,p₀))),
 R.lo i≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi i→c30rTod5OriginalRatioScale false (c i)<δ→

 T=0→∀ (oldDefault:Bool×Q)(terminal:Σ i,Y i),
 let Xlim:=fun (k:Y i)(center:Ω)=>
  let v:=fun x:Ω=>deriv (fun t:ℝ=>(B (mark k)).θ (Fp (t,(B (mark k)).θ.symm x))) 0
  let scr:=c30rTod5GenuineMixedLimitingAngularGram (B (mark k)).g
  let trθ:=fun m:Ω=>trace ((B (mark k)).θ.symm m)
  let h₀:=fun (l:ℝ)(m:Ω)=>let t:=trθ m;actualAngularCapCanonicalFactor l (scr m (v m) (v m)) t.1 t.2.1 t.2.2
  let h₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (v m) (actualAngularCapJitter l)
  let ax:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>h₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+h₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
  actualMeasuredRindlerCapInItsMovingAngularRatio ax (actualTwoRatioRindlerShape 1 1 κ) center (c30rTod5OriginalRatioScale false (c i)) s
 C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit book oldDefault terminal (e i) point s (c30rTod5OriginalRatioScale false (c i)) b pwr m₀ B₀ Xlim:=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:T2Space Q:=H.actualOutsideOrbitT2
 intro angles domains P₀ J₁ uniform
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain e θ i angles room domains 1 1 κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M) uniform
 refine ⟨δ,dp,m₀,mp,B₀,bp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high seed changeCap par t₀ point live xl xh late tZero oldDefault terminal Xlim
 subst T
 let T:ℝ:=0
 have lo:R.lo i=g*(c30rTod5OriginalRatioScale false (c i)/4):=low.trans (by ring)
 have hi:R.hi i=g*(3*c30rTod5OriginalRatioScale false (c i)/4):=high.trans (by ring)
 obtain ⟨k₀,kf,eq,angle,inside,sw,xx,loξ,hiξ,_,_,domain,rp,m,rj,M₀,dε,mm,jε,MB,⟨hp,pow⟩,⟨hj,jet⟩⟩:=pay c p D L A dom read R labels t₀ (page,p₀) g gp point live lo hi xl xh late
 let j:Σ i,Y i:=⟨i,k₀⟩
 let k:=mark k₀
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let ξ:=(L.symm (C.chart (.inr j) point)).1
 let label:=(θ j.1 j.2).symm (L.symm (C.chart (.inr j) point)).2
 let ang:=mark.toOpenPartialHomeomorph.trans (B k).θ
 let center:=ang label
 let r₀:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let side:ℝ:=if ξ<0 then -1 else 1
 let z:=originalClosedPowerAxisPoint (r₀/ε)
 let scr:=c30rTod5GenuineMixedLimitingAngularGram (B k).g
 let vel:=fun x:Ω=>deriv (fun t:ℝ=>(B k).θ (Fp (t,(B k).θ.symm x))) 0
 let a₀:=ang
 let y₀:=θ j.1 j.2
 let r:=fun w:E=>ε*(axisRead 1 w)
 let t:=axisRead (0:Ix4)
 let a:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) (mark.symm ((B k).θ.symm (a w)))
 let signedZ:=fun w:E=>L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w))
 let q:=fun w:E=>((C.chart (.inr j)).symm (signedZ w)).val.2.val
 let x:=fun w:E=>c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape 1 1 κ w
 let ab:=fun w:E=>(r w*Real.exp (κ*t w),r w*Real.exp (-(κ*t w)))

 let h:=actualMixedCorotatingSignedRatioInverse L side g ε T center P a₀ y₀
 let raw:=fun u:E=>c30rTod5RawFromOneActualOriginalHome N Qe C (.inr j) page p₀ s (actualAxisRepack u).2
 let win:=book.physicalRoomBook (page,p₀) j
 let W:=win.physicalFilling
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,Y i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let tr:=fun y:Y j.1=>trace (mark y)
 let h₀:=fun (l:ℝ)(m:Ω)=>let t:=trace ((B k).θ.symm m);actualAngularCapCanonicalFactor l (scr m (vel m) (vel m)) t.1 t.2.1 t.2.2
 let h₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (vel m) (actualAngularCapJitter l)
 let ax:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>h₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+h₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
 let cap:=actualMeasuredRindlerCapInItsMovingAngularRatio ax (actualTwoRatioRindlerShape 1 1 κ) center ε s
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b pwr a (w 1) else 0
 let aPow:=ε^pwr
 have rlabel:R.label j=i:=congrFun labels j
 have result:=every_real_point_of_a_registered_mixed_active_physical_band_pays_both_barriers_and_the_full_first_jet_in_the_actual_original_graph_coordinates N Qe e θ j mark G κ η l P Fp B trace k ((angles k₀) '' K k₀) b pwr γ hp hj rp m rj M₀ δ pow jet domain c p D L A dom read native p₀ page g gp shape T s R O F sS book installed (rlabel.symm ▸ kind) (rlabel.symm ▸ unitG) (rlabel.symm ▸ unitT) (rlabel.symm ▸ grav) (rlabel.symm ▸ scale) (rlabel.symm ▸ low) (rlabel.symm ▸ high) point sw (seed k₀) (changeCap k₀) par loξ hiξ angle inside late dε jε
 obtain ⟨spt,coord,price,det,pp,pm,curv₁,curv₂,dif,inv,one,all⟩:=result
 have ep:0≤ε:=by change 0≤4*Real.exp (-(c i));positivity
 have amp:0≤aPow:=Real.rpow_nonneg ep _
 have v:m₀*aPow≤m*aPow:=mul_le_mul_of_nonneg_right mm amp
 have upper:chartVectorDivergence active (stationaryGraphNormalCoord active (slope aPow)) z≤ -(m*aPow):=by simpa only [neg_mul] using curv₁
 have shell:=every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark e c p θ D L A dom read R j (page,p₀) g gp shape point sw ang P loξ hiξ angle
 obtain ⟨hz,sg,ztime,rz,band,rplus,_,realangle,_,toOld,_,_,tg,_,_,_⟩:=shell
 have slots(w:E):(actualAxisRepack (h w)).1=T+axisRead 0 w ∧ (actualAxisRepack (h w)).2=signedZ w:=by
   change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_ ∧ (actualAxisRepack (actualAxisRepack.symm (_, _))).2=_
   simp only [ContinuousLinearEquiv.apply_symm_apply];exact ⟨rfl,rfl⟩
 have cz:ContinuousAt signedZ z:=by
   have eq:(fun w:E=>(actualAxisRepack (h w)).2)=signedZ:=funext fun w=>(slots w).2
   rw [←eq]
   exact (actualAxisRepack.continuous.continuousAt.comp (f:=h) dif.continuousAt).snd
 have rr(w:E):(L.symm (signedZ w)).1=side*g*ε*(axisRead 1 w-1/4):=by
   change (L.symm (L (_, _))).1=_
   rw [L.symm_apply_apply]
 have ratio:axisRead 1 z∈Icc (1/2:ℝ) 1:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.1
 have germ:=each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ e c p θ D L A dom read j g gp shape side sg signedZ z cz tg ratio rr

 have epspos:0<ε:=by change 0<4*Real.exp (-(c i));positivity
 have window:0<z 1:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ratio.1
 let σ₀:=(1:ℝ)
 have sign0:σ₀=1∨σ₀=-1:=Or.inl rfl
 have fOpen:∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ h O:=by
   have hh:=c30r_all_nondegenerate_boost_receivers_of_the_actual_installed_end_have_a_single_open_smooth_material_rechart_for_either_clock_orientation L P Ps ang (θ i k₀) (angleInv k₀) (θs k₀) side g ε T σ₀ center z realangle toOld
   exact hh.2
 have trueR:ε*z 1=Real.exp (-((e i) point.val.2.val).1):=by
   rw [coord,neg_neg,Real.exp_log rplus]
   exact rz
 have pressure:ActualMaterialPowerSignsAt active ε b pwr m₀ false z:=⟨pp,pm,upper.trans (neg_le_neg v),v.trans curv₂⟩
 have t0:(h z) 0=0:=by
   change (actualAxisRepack (h z)).1=0
   rw [(slots z).1,ztime]
   simp [T]
 have trd:∀ᶠ w in 𝓝 z,σ₀*(h w) 0=w 0:=by
   filter_upwards with w
   change σ₀*(actualAxisRepack (h w)).1=w 0
   rw [(slots w).1]
   change 1*(0+w 0)=w 0;ring
 have er:∀ᶠ w in 𝓝 z,pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=signedZ w ∧
    (e i) (pts w).val.2.val=(-Real.log (ε*w 1),(θ i k₀).symm (L.symm (signedZ w)).2):=
   germ.mono (fun _ v=>⟨v.1,v.2.1,v.2.2.2.2.2⟩)
 have facts:=originalPositiveSwitchChartKeepsItsOwnMetricGermAndRadius6 book s sS oldDefault (page,p₀) (page,p₀) terminal j (e i) point sw h signedZ (fun w=>(slots w).2) z ε σ₀ epspos window cz _ spt t0 er trd
 obtain ⟨home,centered,rows,metric⟩:=facts
 refine ⟨k₀,center,h,z,σ₀,active,epspos,window,sign0,trueR,home,centered,inv,fOpen,rows,metric,?_,pressure⟩
 exact price.trans (mul_le_mul_of_nonneg_right MB epspos.le)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_ordinary_gaussian_closed_transitions_of_the_same_positive_parameter_double_keep_the_true_original_metric_limit_and_both_power_prices_at_every_angle
#print axioms EMClassification.C30RSeatEnds.c30rTod6_both_mixed_original_positive_ends_of_the_same_installed_parameter_double_keep_their_actual_moving_metric_limit_and_both_power_prices_on_the_closed_shoulders
