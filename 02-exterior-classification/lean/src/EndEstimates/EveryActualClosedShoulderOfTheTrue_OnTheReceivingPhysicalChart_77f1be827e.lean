import C30RTod6AllTheGenuineOrdinaryAndMixedPositiveClosedShouldersRequireOnlyTheTrueChartTargetRankOneReadInTheVerySameInstalledPhysicalFilling
import C30RTod6TheSameThreePhysicalErnstTracesGiveAUniversalPositiveLowerClockFactorForTheWholeClosedParameterIntervalAndAUniformNegativePriceForItsGenuineTravelPhase
import C30RTod6TheActualOrdinaryAndMixedCompensatedRatioMapsHaveExactlyTheStationarySignedTimeMinusTheMeasuredOriginalAngularGeneratorAsTheirOwnTimeColumn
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
private theorem twiceTheTrueTimeOrientationIsOneActualFourPair6 (A:Matrix Ix4 Ix4 ℝ)(v:E)(σ:ℝ)(s:σ=1∨σ= -1):
 actualFillingPair4 A (σ • v) (σ • v)=actualFillingPair4 A v v:=by
 rcases s with rfl|rfl
 · simp
 · simp [actualFillingPair4]

theorem c30rTod6_every_genuine_closed_shoulder_of_the_actual_ordinary_end_has_a_receiving_physical_angular_window_on_which_its_stationary_minus_angular_travel_is_uniformly_timelike_for_the_same_installed_filling (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 [ChartedSpace Ω (Y i)] (J₀:ℝ→ℝ×Y i→M)(κ σ l η:ℝ)(P:StationaryFlow (Y i))
 (T₀:ℝ)(B:∀m:Y i,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y i→ℝ×ℝ×ℝ)
 (sc:Y i→Ω→Bil)(velocity:Y i→Ω→Ω) (b pwr:ℝ)
 [IsManifold PC ∞ (Y i)] (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (σsigned:σ=1∨σ=-1)
 (room:Y i→Set Ω)(kp:0<κ)
 (screen:∀(k:Y i)(p:Ω),p∈room k→p∈(chartAt Ω k).target→0≤sc k p (velocity k p) (velocity k p)):
 let angles:=fun k:Y i=>chartAt Ω k
 let domains:Y i→Set E:=fun k:Y i=>(B k).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U b pwr originalClosedPowerAxisWindow
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U originalClosedPowerAxisWindow
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains angles (fun k=>(θ i k).source) room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→
 ∃(finite:Finset (Y i))(δ:ℝ),0<δ ∧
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
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)
 (par:s∈Icc (0:ℝ) 1)
 (t₀:Y i)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (live:point∈R.physicalRoom (.switch ⟨i,t₀⟩ (page,p₀))),
 R.lo i≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi i→c30rTod5OriginalRatioScale false (c i)<δ→

 ∀(oldDefault:Bool×Q)(terminal:Σ i,Y i),∃k∈finite,
 let j:Σ i,Y i:=⟨i,k⟩
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c i)
 let yz:=C.chart (.inr j) point
 let y:=(e i point.val.2.val).2
 let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.Y j (s,(L.symm yz).2)))
 let rate:=actualFillingPair4 ((book.actualWholePhysicalFill oldDefault terminal).actualTensor s (.inr j) yz) v v
 point∈R.physicalRoom (.switch j (page,p₀)) ∧ y∈(θ i k).source ∧
 (angles k) y∈room k ∧ Real.exp (-((e i) point.val.2.val).1)∈Icc (ε/2) ε ∧ ε⁻¹^2*rate≤ -(κ^2/16) ∧ rate<0:=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:T2Space Q:=H.actualOutsideOrbitT2
 intro angles domains P₀ J₁ uniform
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain e θ i angles room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M) uniform
 obtain ⟨δ₁,d₁,margin⟩:=c30rTod6_one_uniform_actual_negative_price_on_both_positive_shoulders_follows_from_their_physical_jet_price_and_three_original_Ernst_readings κ B₀ kp bp
 refine ⟨Fₗ,min δ δ₁,lt_min dp d₁,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high θf θb seed changeCap par t₀ point live xl xh small oldDefault terminal
 have late:=small.trans_le (min_le_left _ _)
 have toMargin:=small.trans_le (min_le_right _ _)
 have lo:R.lo i=g*(c30rTod5OriginalRatioScale false (c i)/4):=low.trans (by ring)
 have hi:R.hi i=g*(3*c30rTod5OriginalRatioScale false (c i)/4):=high.trans (by ring)
 obtain ⟨k₀,kf,eq,angle,inside,sw,xx,loξ,hiξ,_,inRoom,domain,rp,m,rj,M₀,dε,mm,jε,MB,⟨hp,pow⟩,⟨hj,jet⟩⟩:=pay c p D L A dom read R labels t₀ (page,p₀) g gp point live lo hi xl xh late

 let Ttrace:=c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i (tr)
 let F':=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F Ttrace
 let book':=c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap book F'
 have tar(j:Σ i,Y i):Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=
   c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles e c p θ _ A dom read j
 obtain ⟨allCap,matching⟩:=c30rTod6_complete_the_same_actual_angular_cap_and_preserve_its_metric_on_every_true_switch_chart θ i (tr) O F book s sS installed tar changeCap
 have own(j:Σ i,Y i)(v:SpaceModel):book'.model j s v=F'.producesIntrinsicCaps.writtenModel j s v:=rfl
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
 let win:=book'.physicalRoomBook (page,p₀) j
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
 have result:=every_real_point_of_a_registered_ordinary_active_physical_band_pays_both_barriers_and_the_full_first_jet_in_the_actual_original_graph_coordinates N Qe e θ j k J₀ κ σ l η P T₀ B γ tr scr V₀ ((angles k₀) '' K k₀) b pwr hp hj rp m rj M₀ δ pow jet domain c p D L A dom read native p₀ page g gp shape T s R O F' sS book' own (rlabel.symm ▸ kind) (rlabel.symm ▸ unitG) (rlabel.symm ▸ unitT) (rlabel.symm ▸ grav) (rlabel.symm ▸ scale) (rlabel.symm ▸ low) (rlabel.symm ▸ high) point sw (θf k₀) (θb k₀) (seed k₀) (allCap k₀) par loξ hiξ angle inside late dε jε
 obtain ⟨spt,coord,price,det,pp,pm,curv₁,curv₂,dif,inv,one,all⟩:=result
 have shell:=every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark e c p θ D L A dom read R j (page,p₀) g gp shape point sw ang P loξ hiξ angle
 obtain ⟨hz,sg,ztime,rz,band,rplus,atFoot,realangle,atLabel,toOld,_,atChart,tg,_,_,_⟩:=shell
 have slots(w:E):(actualAxisRepack (h w)).1=T+σ*(axisRead 0 w) ∧ (actualAxisRepack (h w)).2=signedZ w:=by
   change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_ ∧ (actualAxisRepack (actualAxisRepack.symm (_, _))).2=_
   simp only [ContinuousLinearEquiv.apply_symm_apply];exact ⟨rfl,rfl⟩

 have eps:0<ε:=by change 0<4*Real.exp (-(c i));positivity
 have zrate:axisRead 1 z∈Icc (1/2:ℝ) 1:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.1
 let name:C30RTod5SignedFillIndex H (Σ i,Y i):=.inr j
 let yz:=C.chart name point
 let qθ:=(L.symm yz).2
 have home:point∈(C.chart name).source:=R.physicalRoom_home (.switch j (page,p₀)) sw
 have seq:(actualAxisRepack (h z)).2=yz:=(slots z).2.trans atChart
 have foot:θ i k₀ (u z)=qθ:=by
   have eq:=congrArg (fun c:SpaceModel=>(L.symm c).2) atChart
   change (L.symm (L (_,θ i k₀ (u z)))).2=qθ at eq
   simpa only [ContinuousLinearEquiv.symm_apply_apply] using eq
 have qok:qθ∈(θ i k₀).target:=foot ▸ (θ i k₀).map_source toOld
 let phase:=actualAxisRepack.symm ((1:ℝ),L (0,-F.Y j (s,qθ)))
 have sameVelocity:F.Y j (s,qθ)=σ • deriv (fun t:ℝ=>θ i k₀ (P.eval t (u z))) 0:=by
   have f₀:(F.Y j (s,qθ))=O.Y j (1,qθ):=(changeCap k₀ qθ qok).2.2
   rw [f₀,←foot]
   exact (seed k₀ (u z) toOld).2.2
 have col:fderiv ℝ h z (eAxis 0)=σ • phase:=by
   dsimp only [phase]
   rw [sameVelocity]
   exact c30rTod6_on_the_same_ordinary_physical_shoulder_the_actual_ratio_time_leg_is_the_signed_native_compensated_travel_phase L side g ε T σ σsigned center P Ps ang (θ i k₀) (contMDiffOn_chart_symm (I:=PC)) (θf k₀) z realangle toOld
 let target:=book.actualWholePhysicalFill oldDefault terminal
 let Zcur:Cov2:=fun u:SpaceTimeModel=>target.actualTensor s name (actualAxisRepack u).2
 have swap:=(c30rTod6_the_actual_switch_of_two_physically_identical_cap_representatives_has_the_same_four_tensor_in_every_real_receiving_chart book' book (page,p₀) oldDefault j terminal j (page,p₀) s sS (matching j) point sw name home)
 have hit:Zcur (h z)=target.actualTensor s name yz:=by
   change target.actualTensor s name (actualAxisRepack (h z)).2=_; rw [seq]
 have hm:active z=ε⁻¹^2 • ((Jac z).transpose*Zcur (h z)*Jac z):=by
   change ε⁻¹^2 • ((Jac z).transpose*(book'.actualWholePhysicalFill (page,p₀) j).actualTensor s name (C.chart name (pts z))*Jac z) = _
   have atP:pts z=point:=spt
   rw [atP,hit]
   exact congrArg (fun t:Matrix Ix4 Ix4 ℝ=>ε⁻¹^2 • ((Jac z).transpose*t*Jac z)) swap
 have cost:‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet cap₀ z‖≤B₀*ε:=price.trans (mul_le_mul_of_nonneg_right MB eps.le)
 have vals:=c30rTod6_the_actual_active_switch_jet_prices_the_physical_time_leg_of_its_same_compensated_map_by_the_exact_stationary_height_on_the_original_moving_mark μ μ⁻¹ κ s ε B₀ H₀ H₂ center h Zcur active z (dif.differentiableAt (by simp)) hm cost
 change |ε⁻¹^2*actualFillingPair4 (Zcur (h z)) (fderiv ℝ h z (eAxis 0)) (fderiv ℝ h z (eAxis 0))+
     H₀ s (center+ε • (z 2,z 3))*(μ*μ⁻¹)*(κ*z 1)^2|≤B₀*ε at vals
 have atc:center+ε • (z 2,z 3)=center:=atFoot
 have muc:μ≠0:=(Real.sqrt_pos.mpr (half_pos kp)).ne'
 rw [atc,col,twiceTheTrueTimeOrientationIsOneActualFourPair6 _ phase σ σsigned,hit,mul_inv_cancel₀ muc,mul_one] at vals
 let coeff:=scr center (V₀ center) (V₀ center)
 let tr₀:=tr (a₀.symm center)
 have qpos:0≤coeff:=screen k₀ center (inRoom inside) ((angles k₀).map_source angle)
 let rate:=actualFillingPair4 (target.actualTensor s name yz) phase phase
 have numeric:|ε⁻¹^2*rate+actualAngularCapCanonicalFactor s coeff tr₀.1 tr₀.2.1 tr₀.2.2*(κ*(z 1))^2|≤B₀*ε:=vals
 have paid:=margin ε ⟨eps,toMargin⟩ s par coeff qpos tr₀.1 tr₀.2.1 tr₀.2.2 (z 1) zrate rate numeric
 have trueBand:Real.exp (-((e i) point.val.2.val).1)∈Icc (ε/2) ε:=by
   rw [coord,neg_neg,Real.exp_log rplus]
   exact band
 refine ⟨k₀,kf,sw,?_,?_,trueBand,paid⟩
 · change (e i point.val.2.val).2∈(θ i k₀).source
   rw [←eq,←atLabel]; exact toOld
 · change angles k₀ (e i point.val.2.val).2∈room k₀
   rw [←eq];exact inRoom inside

theorem c30rTod6_every_genuine_closed_shoulder_of_either_actual_mixed_end_has_a_receiving_physical_angular_window_on_which_its_stationary_minus_angular_travel_is_uniformly_timelike_for_the_same_installed_filling (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 {Z:Type*}[TopologicalSpace Z](mark:Y i≃ₜ Z)[ChartedSpace Ω (Y i)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y i))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ) (b pwr:ℝ)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)
 [IsManifold PC ∞ (Y i)] (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (angleInv:∀k:Y i,let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ;ContMDiffOn PC PC ∞ a.symm a.target)
 (θs:∀y:Y i,ContMDiffOn PC PC ∞ (θ i y) (θ i y).source)
 (room:Y i→Set Ω)(kp:0<κ)
 (screen:∀(k:Y i)(p:Ω),p∈room k→p∈(mark.toOpenPartialHomeomorph.trans (B (mark k)).θ).target→let a:=(B (mark k)).θ;let v:=deriv (fun t:ℝ=>a (Fp (t,a.symm p))) 0
   0≤c30rTod5GenuineMixedLimitingAngularGram (B (mark k)).g p v v):
 let angles:=fun k:Y i=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let domains:Y i→Set E:=fun k:Y i=>(B (mark k)).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U b pwr originalClosedPowerAxisWindow γ
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U originalClosedPowerAxisWindow γ
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains angles (fun k=>(θ i k).source) room domains 1 1 κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→
 ∃(finite:Finset (Y i))(δ:ℝ),0<δ ∧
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
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=trace (mark (z₀.symm q))
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)
 (par:s∈Icc (0:ℝ) 1)
 (t₀:Y i)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (live:point∈R.physicalRoom (.switch ⟨i,t₀⟩ (page,p₀))),
 R.lo i≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi i→c30rTod5OriginalRatioScale false (c i)<δ→

 ∀(oldDefault:Bool×Q)(terminal:Σ i,Y i),∃k∈finite,
 let j:Σ i,Y i:=⟨i,k⟩
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c i)
 let yz:=C.chart (.inr j) point
 let y:=(e i point.val.2.val).2
 let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.Y j (s,(L.symm yz).2)))
 let rate:=actualFillingPair4 ((book.actualWholePhysicalFill oldDefault terminal).actualTensor s (.inr j) yz) v v
 point∈R.physicalRoom (.switch j (page,p₀)) ∧ y∈(θ i k).source ∧
 (angles k) y∈room k ∧ Real.exp (-((e i) point.val.2.val).1)∈Icc (ε/2) ε ∧ ε⁻¹^2*rate≤ -(κ^2/16) ∧ rate<0:=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:T2Space Q:=H.actualOutsideOrbitT2
 intro angles domains P₀ J₁ uniform
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain e θ i angles room domains 1 1 κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M) uniform
 obtain ⟨δ₁,d₁,margin⟩:=c30rTod6_one_uniform_actual_negative_price_on_both_positive_shoulders_follows_from_their_physical_jet_price_and_three_original_Ernst_readings κ B₀ kp bp
 refine ⟨Fₗ,min δ δ₁,lt_min dp d₁,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high seed changeCap par t₀ point live xl xh small oldDefault terminal
 have late:=small.trans_le (min_le_left _ _)
 have toMargin:=small.trans_le (min_le_right _ _)
 have lo:R.lo i=g*(c30rTod5OriginalRatioScale false (c i)/4):=low.trans (by ring)
 have hi:R.hi i=g*(3*c30rTod5OriginalRatioScale false (c i)/4):=high.trans (by ring)
 obtain ⟨k₀,kf,eq,angle,inside,sw,xx,loξ,hiξ,_,inRoom,domain,rp,m,rj,M₀,dε,mm,jε,MB,⟨hp,pow⟩,⟨hj,jet⟩⟩:=pay c p D L A dom read R labels t₀ (page,p₀) g gp point live lo hi xl xh late

 let Ttrace:=c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i (fun y:Y i=>trace (mark y))
 let F':=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F Ttrace
 let book':=c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap book F'
 have tar(j:Σ i,Y i):Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=
   c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles e c p θ _ A dom read j
 obtain ⟨allCap,matching⟩:=c30rTod6_complete_the_same_actual_angular_cap_and_preserve_its_metric_on_every_true_switch_chart θ i (fun y:Y i=>trace (mark y)) O F book s sS installed tar changeCap
 have own(j:Σ i,Y i)(v:SpaceModel):book'.model j s v=F'.producesIntrinsicCaps.writtenModel j s v:=rfl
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
 let win:=book'.physicalRoomBook (page,p₀) j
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
 have result:=every_real_point_of_a_registered_mixed_active_physical_band_pays_both_barriers_and_the_full_first_jet_in_the_actual_original_graph_coordinates N Qe e θ j mark G κ η l P Fp B trace k ((angles k₀) '' K k₀) b pwr γ hp hj rp m rj M₀ δ pow jet domain c p D L A dom read native p₀ page g gp shape T s R O F' sS book' own (rlabel.symm ▸ kind) (rlabel.symm ▸ unitG) (rlabel.symm ▸ unitT) (rlabel.symm ▸ grav) (rlabel.symm ▸ scale) (rlabel.symm ▸ low) (rlabel.symm ▸ high) point sw (seed k₀) (allCap k₀) par loξ hiξ angle inside late dε jε
 obtain ⟨spt,coord,price,det,pp,pm,curv₁,curv₂,dif,inv,one,all⟩:=result
 have shell:=every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark e c p θ D L A dom read R j (page,p₀) g gp shape point sw ang P loξ hiξ angle
 obtain ⟨hz,sg,ztime,rz,band,rplus,atFoot,realangle,atLabel,toOld,_,atChart,tg,_,_,_⟩:=shell
 have slots(w:E):(actualAxisRepack (h w)).1=T+axisRead 0 w ∧ (actualAxisRepack (h w)).2=signedZ w:=by
   change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_ ∧ (actualAxisRepack (actualAxisRepack.symm (_, _))).2=_
   simp only [ContinuousLinearEquiv.apply_symm_apply];exact ⟨rfl,rfl⟩

 have eps:0<ε:=by change 0<4*Real.exp (-(c i));positivity
 have zrate:axisRead 1 z∈Icc (1/2:ℝ) 1:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.1
 let name:C30RTod5SignedFillIndex H (Σ i,Y i):=.inr j
 let yz:=C.chart name point
 let qθ:=(L.symm yz).2
 have home:point∈(C.chart name).source:=R.physicalRoom_home (.switch j (page,p₀)) sw
 have seq:(actualAxisRepack (h z)).2=yz:=(slots z).2.trans atChart
 have foot:θ i k₀ (u z)=qθ:=by
   have eq:=congrArg (fun c:SpaceModel=>(L.symm c).2) atChart
   change (L.symm (L (_,θ i k₀ (u z)))).2=qθ at eq
   simpa only [ContinuousLinearEquiv.symm_apply_apply] using eq
 have qok:qθ∈(θ i k₀).target:=foot ▸ (θ i k₀).map_source toOld
 let phase:=actualAxisRepack.symm ((1:ℝ),L (0,-F.Y j (s,qθ)))
 have sameVelocity:F.Y j (s,qθ)=deriv (fun t:ℝ=>θ i k₀ (P.eval t (u z))) 0:=by
   have f₀:(F.Y j (s,qθ))=O.Y j (1,qθ):=(changeCap k₀ qθ qok).2.2
   rw [f₀,←foot]
   exact (seed k₀ (u z) toOld).2.2
 have col:fderiv ℝ h z (eAxis 0)=phase:=by
   dsimp only [phase]
   rw [sameVelocity]
   exact c30rTod6_on_the_same_mixed_physical_shoulder_the_actual_ratio_time_leg_is_the_native_compensated_travel_phase L side g ε T center P Ps ang (θ i k₀) (angleInv k₀) (θs k₀) z realangle toOld
 let target:=book.actualWholePhysicalFill oldDefault terminal
 let Zcur:Cov2:=fun u:SpaceTimeModel=>target.actualTensor s name (actualAxisRepack u).2
 have swap:=(c30rTod6_the_actual_switch_of_two_physically_identical_cap_representatives_has_the_same_four_tensor_in_every_real_receiving_chart book' book (page,p₀) oldDefault j terminal j (page,p₀) s sS (matching j) point sw name home)
 have hit:Zcur (h z)=target.actualTensor s name yz:=by
   change target.actualTensor s name (actualAxisRepack (h z)).2=_; rw [seq]
 have hm:active z=ε⁻¹^2 • ((Jac z).transpose*Zcur (h z)*Jac z):=by
   change ε⁻¹^2 • ((Jac z).transpose*(book'.actualWholePhysicalFill (page,p₀) j).actualTensor s name (C.chart name (pts z))*Jac z) = _
   have atP:pts z=point:=spt
   rw [atP,hit]
   exact congrArg (fun t:Matrix Ix4 Ix4 ℝ=>ε⁻¹^2 • ((Jac z).transpose*t*Jac z)) swap
 have cost:‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet cap z‖≤B₀*ε:=price.trans (mul_le_mul_of_nonneg_right MB eps.le)
 have vals:=c30rTod6_the_actual_active_switch_jet_prices_the_physical_time_leg_of_its_same_compensated_map_by_the_exact_stationary_height_on_the_original_moving_mark 1 1 κ s ε B₀ h₀ h₂ center h Zcur active z (dif.differentiableAt (by simp)) hm cost
 change |ε⁻¹^2*actualFillingPair4 (Zcur (h z)) (fderiv ℝ h z (eAxis 0)) (fderiv ℝ h z (eAxis 0))+
     h₀ s (center+ε • (z 2,z 3))*(1*1)*(κ*z 1)^2|≤B₀*ε at vals
 have atc:center+ε • (z 2,z 3)=center:=atFoot
 rw [atc,col,hit,one_mul,mul_one] at vals
 let coeff:=scr center (vel center) (vel center)
 let tr₀:=trace ((B k).θ.symm center)
 have qpos:0≤coeff:=screen k₀ center (inRoom inside) ((angles k₀).map_source angle)
 let rate:=actualFillingPair4 (target.actualTensor s name yz) phase phase
 have numeric:|ε⁻¹^2*rate+actualAngularCapCanonicalFactor s coeff tr₀.1 tr₀.2.1 tr₀.2.2*(κ*(z 1))^2|≤B₀*ε:=vals
 have paid:=margin ε ⟨eps,toMargin⟩ s par coeff qpos tr₀.1 tr₀.2.1 tr₀.2.2 (z 1) zrate rate numeric
 have trueBand:Real.exp (-((e i) point.val.2.val).1)∈Icc (ε/2) ε:=by
   rw [coord,neg_neg,Real.exp_log rplus]
   exact band
 refine ⟨k₀,kf,sw,?_,?_,trueBand,paid⟩
 · change (e i point.val.2.val).2∈(θ i k₀).source
   rw [←eq,←atLabel]; exact toOld
 · change angles k₀ (e i point.val.2.val).2∈room k₀
   rw [←eq];exact inRoom inside

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_genuine_closed_shoulder_of_the_actual_ordinary_end_has_a_receiving_physical_angular_window_on_which_its_stationary_minus_angular_travel_is_uniformly_timelike_for_the_same_installed_filling
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_genuine_closed_shoulder_of_either_actual_mixed_end_has_a_receiving_physical_angular_window_on_which_its_stationary_minus_angular_travel_is_uniformly_timelike_for_the_same_installed_filling
