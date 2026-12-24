import C30RSeatEndsOneFiniteCoverOnTheSameCompactPositiveAngularBodyGivesBothOriginalAndInstalledPowerMarginsAndTheirJointTrueJacobianWindowsR3
import C30RSeatEndsEveryPointPhysicallyRetainedOnEachOfTheThreePositiveEndTypesHasItsOwnTrueOpenUncutMetricPowerAndInvertibleOldChartAtEveryStationaryTimeR2
import C30RSeatEndsEveryPointOnEitherClosedEdgeAndEveryParametricInteriorPointOfTheMixedInstalledPhysicalSwitchAutomaticallyUsesOneOfTheOriginalFiniteReceivingRoomsWithUniformPowerAndJetPricesR2WithTheActualOpenRadius
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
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
set_option maxHeartbeats 0 in
theorem c30r_the_same_joint_double_normal_receiving_cover_directly_pays_both_actual_power_curvatures_at_every_retained_and_every_installed_point_and_the_physical_metric_jet_on_its_true_closed_transition (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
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
 ( ∃(F:Finset (Y i))(δ m:ℝ),0<δ ∧ 0<m ∧ ∀(q:Q)(qe:q∈(e i).source)(O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-((e i) q).1)<δ → ∃k∈F,
 let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let r:=Real.exp (-((e i) q).1)
 let z₀:=originalClosedPowerAxisPoint 1
 let center:=a ((e i) q).2
 let rad:=fun w:E=>r*axisRead 1 w
 let t:=axisRead (0:Ix4)
 let angle:=fun w:E=>center+r • (axisRead 2 w,axisRead 3 w)
 let label:=fun w:E=>P.eval (-t w) (a.symm (angle w))
 let orbit:=fun w:E=>(e i).symm (-Real.log (rad w),label w)
 let x:=fun w:E=>c30rTod5LiftArmScreen center+r • actualTwoRatioRindlerShape 1 1 κ w
 (∀s∈Icc (0:ℝ) 1,OriginalPositiveRetainedPowerReadAt (raw k s r center) b pwr r m z₀) ∧
 OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe
   ((H.flow.eval T)∘((B (mark k)).X∘x)) (fun w=>T+t w) orbit z₀ r (fun s=>raw k s r center) ∧
 orbit z₀=q ∧ HasFDerivAt (fun w:E=>T+t w) (axisRead 0) z₀ ∧ (∀w:E,HasFDerivAt rad (r • axisRead 1) w) ∧
 ∀ᶠ w in 𝓝 z₀,orbit w∈O ∧ orbit w∈(e i).source ∧ ((e i) (orbit w))=(-Real.log (rad w),label w) ∧ (N.product (T+t w,orbit w)).val=H.flow.eval T ((B (mark k)).X (x w))) ∧
 (∃(Fₗ:Finset (Y i))(δ m₀ B₀:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B₀ ∧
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
 ∃k₀∈Fₗ,let j:Σ i,Y i:=⟨i,k₀⟩;let k:=mark k₀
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
 (∀w:E,(actualAxisRepack (h w)).1=T+axisRead 0 w ∧ (actualAxisRepack (h w)).2=signedZ w) ∧
 (∀ᶠ w in 𝓝 z,pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=signedZ w ∧
   c30rTod5PhysicalSignedEndRadius ε ((pts w).val.1/g)=ε*axisRead 1 w ∧
   c30rTod5NativeSignedAffineRadius false ε g (pts w).val.1=ε*axisRead 1 w ∧
   (pts w).val.2.val∈(e j.1).source ∧
   (e j.1) (pts w).val.2.val=(-Real.log (ε*axisRead 1 w),(θ j.1 j.2).symm (L.symm (signedZ w)).2)) ∧
 pts z=point ∧ (e j.1) point.val.2.val=(-Real.log r₀,label) ∧
 ‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet cap z‖≤B₀*ε ∧
 (active z).det<0 ∧ 0<stationaryGraphPressure active (slope aPow) z ∧ 0<stationaryGraphPressure active (slope (-aPow)) z ∧
 chartVectorDivergence active (stationaryGraphNormalCoord active (slope aPow)) z≤ -m₀*aPow ∧
 m₀*aPow≤chartVectorDivergence active (stationaryGraphNormalCoord active (slope (-aPow))) z ∧
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=1 ∧ ∀m:Ix3,Jac z 0 m.succ=0):=by
 classical
 intro angles domains P₀ J₁ raw h
 let both:=both_actual_power_readers_and_their_same_opening_and_first_jet_can_be_consumed_directly_by_the_unmodified_and_closed_switch_point_theorems h
 exact ⟨every_retained_orbit_on_either_mixed_end_has_its_own_invertible_native_spatial_and_time_coordinates_and_radius_gradient_for_the_actual_power_barrier_in_both_stationary_copies N Qe (e i) l mark G κ η P pc flight event B _ room _ b pwr both.1,
   one_physical_receiver_selected_from_the_finite_original_mixed_terminal_cover_pays_the_actual_uniform_two_barriers_and_metric_first_jet_at_every_real_closed_switch_point_of_each_genuine_double_and_records_the_literal_old_radius_as_a_true_open_germ_on_that_same_installed_page N Qe e θ i mark G κ η l P Fp B trace b pwr γ room both.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30r_the_same_joint_double_normal_receiving_cover_directly_pays_both_actual_power_curvatures_at_every_retained_and_every_installed_point_and_the_physical_metric_jet_on_its_true_closed_transition
