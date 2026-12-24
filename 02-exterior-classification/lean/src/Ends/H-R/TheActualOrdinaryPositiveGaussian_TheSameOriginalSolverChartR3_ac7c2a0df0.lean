import C30RSeatEndsAllFourMaterialReceiversAreActuallySmoothOnAGenuineOpenSpacetimeRegionOfTheVerySameInstalledSwitchAndNotJustAtItsMarkedPointR2
import C30RSeatEndsEachGenuineLocalSwitchRoomDeliversItsActualPowerSignsToAnyReceivingChartOfTheSameInstalledFillingUsingItsOwnExplicitMeasuredTensorR2
import C30RSeatEndsEveryPointOnEitherClosedEdgeAndEveryParametricInteriorPointOfTheOrdinaryInstalledPhysicalSwitchAutomaticallyUsesOneOfTheOriginalFiniteReceivingRoomsWithUniformPowerAndJetPricesR2WithTheActualOpenRadius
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
theorem the_same_positive_ordinary_Gaussian_component_supplies_on_every_actual_closed_switch_point_the_old_solvers_two_strict_curvatures_of_its_registered_unmodified_even_radial_profile (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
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
 ∃δ>0,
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

 T=0→s=1→∀ (oldDefault:Bool×Q)(terminal:Σ i,Y i)(height:ℝ→ℝ)(ρ lo₀ hi₀ cst:ℝ)
 (wait:Real.exp (-((e i) point.val.2.val).1)-ρ∈Ioo lo₀ hi₀)
 (hs:ContDiffAt ℝ 2 height (Real.exp (-((e i) point.val.2.val).1)-ρ))
 (same:EqOn height (fun arg=>cst+(-b)*(ρ+arg)^pwr) (Ioo lo₀ hi₀))
 (solver:C30RTod5SignedFillIndex H (Σ i,Y i)),
 point∈((A.closedWrittenDoubleCover.repackNative L).chart solver).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt book oldDefault terminal (e i) height ρ point solver:=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:T2Space Q:=H.actualOutsideOrbitT2
 intro angles domains P₀ J₁ uniform
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain e θ i angles room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M) uniform
 refine ⟨δ,dp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high θf θb seed changeCap par t₀ point live xl xh late tZero sOne oldDefault terminal height ρ lo₀ hi₀ cst wait hs same solver sx
 subst s
 subst T
 let s:ℝ:=1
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
 exact book.the_actual_closed_band_read_in_its_own_true_open_switch_and_then_on_the_same_solver_yields_both_curvature_signs_for_its_one_unrounded_profile
    oldDefault (page,p₀) terminal j (e i) point h signedZ (fun w=>(slots w).2) z height ε ρ lo₀ hi₀ cst b pwr σ₀ m₀ epspos mp window sign0 false fOpen inv (trueR.symm ▸ wait) (trueR.symm ▸ hs) same _ spt t0 sw er trd pressure solver sx
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_positive_ordinary_Gaussian_component_supplies_on_every_actual_closed_switch_point_the_old_solvers_two_strict_curvatures_of_its_registered_unmodified_even_radial_profile
