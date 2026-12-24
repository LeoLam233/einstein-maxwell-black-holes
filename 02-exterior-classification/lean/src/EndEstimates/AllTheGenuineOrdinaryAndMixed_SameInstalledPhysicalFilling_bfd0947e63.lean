import C30RTod6TheSameGenuineInstalledClosedSwitchMetricAndItsCofinalPowerFrameAreInvariantUnderChangesOffTheOriginalSignedCapChart
import C30RTod6TheTrueNondegenerateCapHasAnExactRankOneRepresentativeAtEveryWrittenCoordinateWithoutAssumingAnInverseAngularChartOutsideItsDomain
import C30RTod5TheTrueCutTerminalAngleTargetSitsInItsSameOriginalReceivingChartWithoutAnySmoothnessOrOtherChoice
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

open Tod3.StationaryTransform
def c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd
 (θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)(tr:Y i→ℝ×ℝ×ℝ)(j:Σ k,Y k)(q:Ω):ℝ×ℝ×ℝ:=by
 classical
 exact if h:j.1=i then tr (cast (congrArg Y h) ((θ j.1 j.2).symm q)) else (0,0,0)
private theorem onTheOriginalEnd6 (θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)(tr:Y i→ℝ×ℝ×ℝ)(k:Y i)(q:Ω):
 c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i tr ⟨i,k⟩ q=tr ((θ i k).symm q):=by
 classical
 simp [c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd]

theorem c30rTod6_complete_the_same_actual_angular_cap_and_preserve_its_metric_on_every_true_switch_chart
 {K:Set Q}{d:Q→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}{band:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)(tr:Y i→ℝ×ℝ×ℝ)
 (O:C30RTod5OriginalAngularCapSeed R ({1}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R band)
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)(s:ℝ)(hs:s∈band)
 (installed:∀m x,W.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (tar:∀j,Prod.snd '' (A.terminal j).target ⊆ (θ j.1 j.2).target)
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v):
 let trace:=c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i tr
 let P:=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F trace
 let B:=c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap W P
 (∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   P.Γ j (s,q)=l*O.Γ j (1,q) ∧ P.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ P.Y j (s,q)=v) ∧
 (∀j,EqOn (B.model j s) (W.model j s) ((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target):=by
 classical
 intro trace P B
 let rows:=c30rTod6OrdinaryAngularCanonicalWrittenRows O F trace
 have tracked(k:Y i):∀q∈Prod.snd '' (A.terminal ⟨i,k⟩).target,
    F.Γ ⟨i,k⟩ (s,q)=rows.Γ ⟨i,k⟩ (s,q) ∧ F.γ ⟨i,k⟩ (s,q)=rows.γ ⟨i,k⟩ (s,q) ∧ F.Y ⟨i,k⟩ (s,q)=rows.Y ⟨i,k⟩ (s,q):=by
   intro q hq
   simpa only [rows,c30rTod6OrdinaryAngularCanonicalWrittenRows,trace,onTheOriginalEnd6] using
     changeCap k q (tar ⟨i,k⟩ hq)
 refine ⟨?_,?_⟩
 · intro k j z₀ q
   have ck:=(c30rTod6_the_original_rank_one_formula_in_the_actual_angular_chart_alone_pays_the_complete_written_cap_input_on_both_closed_shoulders O F trace ⟨i,k⟩ s (tracked k)).1 q
   simpa only [j,z₀,c30rTod6OrdinaryAngularCanonicalWrittenRows,trace,onTheOriginalEnd6] using ck
 · intro j x hx
   have same:=c30rTod6_the_whole_physical_cap_matrix_is_independent_of_its_rows_outside_the_actual_signed_chart F
     (c30rTod6PrescribeOffChartAngularRows F rows)
     (c30rTod6_prescribing_angular_values_only_outside_the_real_terminal_domain_keeps_the_entire_physical_book F rows) j s hs x hx
   exact same.trans (installed j x).symm

theorem c30rTod6_the_ordinary_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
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
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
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
 obtain ⟨δ,dp,m₀,mp,B₀,bp,pay⟩:=c30rTod6_the_actual_ordinary_gaussian_closed_transitions_of_the_same_positive_parameter_double_keep_the_true_original_metric_limit_and_both_power_prices_at_every_angle
   N Qe e θ i J₀ κ σ l η P T₀ B γ tr sc velocity b pwr Ps σsigned room uniform
 refine ⟨δ,dp,m₀,mp,B₀,bp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high θf θb seed changeCap par t₀ point live xl xh late tZero oldDefault terminal Xlim
 let τ₀:=c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i tr
 let F':=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F τ₀
 let book':=c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap book F'
 have tar(j:Σ i,Y i):Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=
   c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles e c p θ _ A dom read j
 obtain ⟨change,matching⟩:=c30rTod6_complete_the_same_actual_angular_cap_and_preserve_its_metric_on_every_true_switch_chart θ i tr O F book s sS installed tar changeCap
 have own(j:Σ i,Y i)(v:SpaceModel):book'.model j s v=F'.producesIntrinsicCaps.writtenModel j s v:=rfl
 have frame:=pay c p D L A dom read native p₀ page g gp shape T s R labels O F' sS book' own kind unitG unitT grav scale low high θf θb seed change par t₀ point live xl xh late tZero oldDefault terminal
 exact c30rTod6_the_real_closed_shoulder_keeps_the_same_frame_limit_price_and_both_curvatures_when_only_off_target_cap_values_change
   book' book oldDefault oldDefault terminal terminal ⟨i,t₀⟩ (page,p₀) s sS (matching _) (e i) point live
   (c30rTod5OriginalRatioScale false (c i)) b pwr m₀ B₀ Xlim frame

theorem c30rTod6_both_mixed_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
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
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=trace (mark (z₀.symm q))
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
 obtain ⟨δ,dp,m₀,mp,B₀,bp,pay⟩:=c30rTod6_both_mixed_original_positive_ends_of_the_same_installed_parameter_double_keep_their_actual_moving_metric_limit_and_both_power_prices_on_the_closed_shoulders
   N Qe e θ i mark G κ η l P Fp B trace b pwr γ Ps angleInv θs room uniform
 refine ⟨δ,dp,m₀,mp,B₀,bp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape T s R labels Spar O F sS book installed kind unitG unitT grav scale low high seed changeCap par t₀ point live xl xh late tZero oldDefault terminal Xlim
 let τ₀:=c30rTod6OriginalWrittenTraceOnTheSpecifiedPositiveEnd θ i (fun y:Y i=>trace (mark y))
 let F':=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F τ₀
 let book':=c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap book F'
 have tar(j:Σ i,Y i):Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=
   c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles e c p θ _ A dom read j
 obtain ⟨change,matching⟩:=c30rTod6_complete_the_same_actual_angular_cap_and_preserve_its_metric_on_every_true_switch_chart θ i (fun y:Y i=>trace (mark y)) O F book s sS installed tar changeCap
 have own(j:Σ i,Y i)(v:SpaceModel):book'.model j s v=F'.producesIntrinsicCaps.writtenModel j s v:=rfl
 have frame:=pay c p D L A dom read native p₀ page g gp shape T s R labels O F' sS book' own kind unitG unitT grav scale low high seed change par t₀ point live xl xh late tZero oldDefault terminal
 exact c30rTod6_the_real_closed_shoulder_keeps_the_same_frame_limit_price_and_both_curvatures_when_only_off_target_cap_values_change
   book' book oldDefault oldDefault terminal terminal ⟨i,t₀⟩ (page,p₀) s sS (matching _) (e i) point live
   (c30rTod5OriginalRatioScale false (c i)) b pwr m₀ B₀ Xlim frame

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_ordinary_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames
#print axioms EMClassification.C30RSeatEnds.c30rTod6_both_mixed_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames
