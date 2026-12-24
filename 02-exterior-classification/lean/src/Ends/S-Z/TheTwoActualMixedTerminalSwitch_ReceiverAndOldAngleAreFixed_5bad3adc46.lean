import C30RSeatEndsTheGenuineInstalledFillingOnBothMixedEndsAtEveryActualClosedSwitchHasOppositePowerBarrierCurvaturesAndPositiveGraphPressureFromItsOriginalPhysicalDataR4
import C30RSeatEndsTheRealInstalledNonlinearMetricOnEitherMixedPhysicalSwitchHasItsFirstFourCoordinateJetWithinOneUniformLinearErrorOfItsOwnMovingSharpCapIncludingTheClosedBandEdges
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

def ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,J i)
 {Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜ Z)[ChartedSpace Ω (Y j.1)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y j.1))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ)(k:Z)(Kc:Set Ω) (b pwr:ℝ)(Window:Set E)
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ):Prop:=
 let scr:=c30rTod5GenuineMixedLimitingAngularGram (B k).g
 let vel:=fun x:Ω=>deriv (fun t:ℝ=>(B k).θ (Fp (t,(B k).θ.symm x))) 0
 let a₀:=mark.toOpenPartialHomeomorph.trans (B k).θ
 let y₀:=θ j.1 j.2
 let slope:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b pwr a (w 1) else 0
 ∃δ>0,∃cmin>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (p₀:Q)(page:Bool)(g:ℝ)(_gp:0<g)(_shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 (center:Ω)(side T s:ℝ)(_signed:|side|=1) {Λ:Type*} [Fintype Λ]
 (R:C30RTod5ActualSameTruncationShellRoster A L Λ){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar) (_sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (_installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (_kind:F.kind (R.label j)=.nondegenerate)(_unitG:F.gapUnits (R.label j)=g)(_unitT:F.timeUnits (R.label j)=1)
 (_grav:F.κ (R.label j)=κ)(_scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
 (_low:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)(_high:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
 (z:E),
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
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
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,J i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let tr:=fun y:Y j.1=>trace (mark y)
 (∀y∈y₀.source,O.Γ j (1,y₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,y₀ y) v w=γ y (mfderiv PC PC y₀.symm (y₀ y) v) (mfderiv PC PC y₀.symm (y₀ y) w)) ∧ O.Y j (1,y₀ y)=deriv (fun t:ℝ=>y₀ (P.eval t y)) 0)→
 (∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (y₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)→
 (s∈Icc (0:ℝ) 1) → (center∈Kc) → (ε<δ) → (z∈Window) → (a z∈a₀.target) → (signedZ z∈C.trueTransitionDomain (.inr j) (.inl (page,p₀))) → (r z∈Ioo (0:ℝ) η) → (l < -Real.log (r z)) → (u z∈y₀.source) → (signedZ z∈(C.chart (.inr j)).target) → (ab z∈truePositiveNormalSquare η) → (x z∈(B k).O) → (pts z∈W.room loc) →
 let aPow:=ε^pwr
 (active z).det<0 ∧ 0<stationaryGraphPressure active (slope aPow) z ∧ 0<stationaryGraphPressure active (slope (-aPow)) z ∧
 chartVectorDivergence active (stationaryGraphNormalCoord active (slope aPow)) z≤ -cmin*aPow ∧
 cmin*aPow≤chartVectorDivergence active (stationaryGraphNormalCoord active (slope (-aPow))) z ∧
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=1 ∧ ∀m:Ix3,Jac z 0 m.succ=0

def ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,J i)
 {Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜ Z)[ChartedSpace Ω (Y j.1)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y j.1))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ)(k:Z)(Kc:Set Ω) (Window:Set E)
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ):Prop:=
 let scr:=c30rTod5GenuineMixedLimitingAngularGram (B k).g
 let vel:=fun x:Ω=>deriv (fun t:ℝ=>(B k).θ (Fp (t,(B k).θ.symm x))) 0
 let a₀:=mark.toOpenPartialHomeomorph.trans (B k).θ
 let y₀:=θ j.1 j.2
 ∃δ>0,∃bound≥0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (p₀:Q)(page:Bool)(g:ℝ)(_gp:0<g)(_shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 (center:Ω)(side T s:ℝ)(_signed:|side|=1) {Λ:Type*} [Fintype Λ]
 (R:C30RTod5ActualSameTruncationShellRoster A L Λ){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar) (_sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (_installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (_kind:F.kind (R.label j)=.nondegenerate)(_unitG:F.gapUnits (R.label j)=g)(_unitT:F.timeUnits (R.label j)=1)
 (_grav:F.κ (R.label j)=κ)(_scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
 (_low:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)(_high:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
 (z:E),
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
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
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,J i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let tr:=fun y:Y j.1=>trace (mark y)
 (∀y∈y₀.source,O.Γ j (1,y₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,y₀ y) v w=γ y (mfderiv PC PC y₀.symm (y₀ y) v) (mfderiv PC PC y₀.symm (y₀ y) w)) ∧ O.Y j (1,y₀ y)=deriv (fun t:ℝ=>y₀ (P.eval t y)) 0)→
 (∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (y₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)→
 (s∈Icc (0:ℝ) 1) → (center∈Kc) → (ε<δ) → (z∈Window) → (a z∈a₀.target) → (signedZ z∈C.trueTransitionDomain (.inr j) (.inl (page,p₀))) → (r z∈Ioo (0:ℝ) η) → (l < -Real.log (r z)) → (u z∈y₀.source) → (signedZ z∈(C.chart (.inr j)).target) → (ab z∈truePositiveNormalSquare η) → (x z∈(B k).O) → (pts z∈W.room loc) →
 let h₀:=fun (l:ℝ)(m:Ω)=>let t:=trace ((B k).θ.symm m);actualAngularCapCanonicalFactor l (scr m (vel m) (vel m)) t.1 t.2.1 t.2.2
 let h₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (vel m) (actualAngularCapJitter l)
 let ax:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>h₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+h₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
 let cap:=actualMeasuredRindlerCapInItsMovingAngularRatio ax (actualTwoRatioRindlerShape 1 1 κ) center ε s
 ‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet cap z‖≤bound*ε ∧
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=1 ∧ ∀m:Ix3,Jac z 0 m.succ=0

theorem the_two_sided_power_barrier_and_the_full_first_jet_of_a_single_installed_actual_mixed_end_are_simultaneously_controlled_in_the_same_physical_clock_and_receiving_frame
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,J i)
 {Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜ Z)[ChartedSpace Ω (Y j.1)][IsManifold PC ∞ (Y j.1)]
 (G:Ω×Z→M)(κ η l:ℝ)(ηp:0<η)(P:StationaryFlow (Y j.1))
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×Y j.1=>P.eval t.1 t.2))
 (Fp:ℝ×Z→Z)(fc:Continuous Fp)(id₀:∀y,Fp (0,y)=y)
 (move:∀p∈truePositiveNormalSquare η,∀t:ℝ,(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2)∈truePositiveNormalSquare η→∀y,G ((Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2),Fp (t,y))=H.flow.eval t (G (p,y)))
 (sameP:∀t y,mark (P.eval t y)=Fp (t,mark y))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(SB:∀k,OriginalCountedSignedSharpRindlerRoom Qe N (B k))
 (U:∀k,OriginalLiteralSignedRindlerPotentialRoom N (B k))(trace:Z→ℝ×ℝ×ℝ)
 (trueRead:∀k,∀y∈(U k).near,let q:=c30rTod5LiftArmScreen ((B k).θ y);trace y=((U k).E₀ q,(U k).B₀ q,(U k).Ψ₀ q))
 (k:Z)(room Kc:Set Ω)(op:IsOpen room)(kc:IsCompact Kc)(kt:Kc⊆room)
 (admit:∀x∈room,x∈(B k).θ.target ∧ (B k).θ.symm x∈(B k).near ∧ (B k).θ.symm x∈(SB k).near)
 (charts:∀x∈room,let y:=(B k).θ.symm x;DifferentiableAt ℝ ((B y).θ∘(B k).θ.symm) x)
 (reverse:∀x∈room,let y:=(B k).θ.symm x;DifferentiableAt ℝ ((B k).θ∘(B y).θ.symm) ((B y).θ y))
 (motion:∀x∈room,let y:=(B k).θ.symm x;DifferentiableAt ℝ (fun t:ℝ=>(B k).θ (Fp (t,y))) 0)
 (kp:0<κ)(b pwr:ℝ)(bp:0<b)(pp:0<pwr)(pl:pwr<1)(Window:Set E)(compact:IsCompact Window)
 (window:∀z∈Window,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ)
 (isom:∀t x u v,γ (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=γ x u v)
 (ti:∀t y,trace (Fp (t,y))=trace y):
 let scr:=c30rTod5GenuineMixedLimitingAngularGram (B k).g
 let vel:=fun x:Ω=>deriv (fun t:ℝ=>(B k).θ (Fp (t,(B k).θ.symm x))) 0
 let a₀:=mark.toOpenPartialHomeomorph.trans (B k).θ
 let y₀:=θ j.1 j.2
 let slope:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b pwr a (w 1) else 0
 (ContMDiffOn PC PC ∞ a₀ a₀.source)→(ContMDiffOn PC PC ∞ a₀.symm a₀.target)→
 (ContMDiffOn PC PC ∞ y₀ y₀.source)→(ContMDiffOn PC PC ∞ y₀.symm y₀.target)→
 (∀m∈room,∀v w:Ω,scr m v w=γ (a₀.symm m) (mfderiv PC PC a₀.symm m v) (mfderiv PC PC a₀.symm m w))→
 ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches N Qe e θ j mark G κ η l P Fp B trace k Kc b pwr Window γ ∧
 ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches N Qe e θ j mark G κ η l P Fp B trace k Kc Window γ:=by
 intro scr vel a₀ y₀ slope af ar yf yr gram
 exact ⟨both_true_mixed_material_ends_have_strict_opposite_power_graph_curvatures_and_positive_pressure_on_the_genuine_installed_double_for_all_original_parameters_and_late_closed_cuts N Qe qa qb qψ e θ j mark G κ η l ηp P flow Fp fc id₀ move sameP event B SB U trace trueRead k room Kc op kc kt admit charts reverse motion kp b pwr bp pp pl Window compact window γ isom ti af ar yf yr gram,
 the_genuine_installed_mixed_physical_switch_metric_owns_its_uniform_full_first_jet_error_against_its_moving_canonical_cap_on_both_closed_edges_and_every_translated_time N Qe qa qb qψ e θ j mark G κ η l ηp P flow Fp fc id₀ move sameP event B SB U trace trueRead k room Kc op kc kt admit charts reverse motion kp b pwr bp pp pl Window compact window γ isom ti af ar yf yr gram⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_sided_power_barrier_and_the_full_first_jet_of_a_single_installed_actual_mixed_end_are_simultaneously_controlled_in_the_same_physical_clock_and_receiving_frame
