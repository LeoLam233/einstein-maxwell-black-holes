import C30RSeatEndsTheSameInstalledPositiveOrdinarySwitchGivesItsEntireCanonicalMetricInOneActualSignedReceivingGermForTheTrueUnequalNormalUnitsAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsTheOriginalPotentialTripletAndTimeGeneratorOnEveryOrdinaryGaussianRoomGiveTheCanonicalMovingRindlerCapOnEverySharedAngularFootByItsRealJacobianR2
import C30RSeatEndsTheActualOrdinaryPositiveGravityGaussianEndPaysBothStrictSignedMeanCurvatureBarriersAndPressuresOfItsFoliatedNonlinearADMSwitchInItsUnequalOriginalNormalUnitsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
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


/-- The price refers to the installed tensor itself, in the signed receiving map. -/
def ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,J i)
 [ChartedSpace Ω (Y j.1)] (k:Y j.1)(J₀:ℝ→ℝ×Y j.1→M)(κ σ l η:ℝ)(P:StationaryFlow (Y j.1))
 (T₀:ℝ)(B:∀m:Y j.1,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y j.1→ℝ×ℝ×ℝ)
 (scr:Ω→Bil)(V₀:Ω→Ω)(Kc:Set Ω) (b pwr:ℝ)(Window:Set E):Prop:=
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b pwr a (w 1) else 0
 ∃δ>0,∃cmin>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
(p₀:Q)(page:Bool)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
(center:Ω)(side T s:ℝ)(signed:|side|=1) {Λ:Type*}[Fintype Λ](R:C30RTod5ActualSameTruncationShellRoster A L Λ){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)(sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (kind:F.kind (R.label j)=.nondegenerate)(unitG:F.gapUnits (R.label j)=g)(unitT:F.timeUnits (R.label j)=1)
 (grav:F.κ (R.label j)=κ)(scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
 (low:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)(high:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
 (z:E),
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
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
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,J i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let cap:=fun w:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack w).2
 let H₀:=fun (l:ℝ)(m:Ω)=>let t:=tr (a₀.symm m);actualAngularCapCanonicalFactor l (scr m (V₀ m) (V₀ m)) t.1 t.2.1 t.2.2
 let H₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (V₀ m) (actualAngularCapJitter l)
 let C₀:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>H₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+H₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
 let old₀:=actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen center) (actualTwoRatioRindlerShape μ μ⁻¹ κ)
 let cap₀:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape μ μ⁻¹ κ) center ε s
 (ContMDiffOn PC PC ∞ θ₀ θ₀.source)→(ContMDiffOn PC PC ∞ θ₀.symm θ₀.target)→
 (∀y∈θ₀.source,O.Γ j (1,θ₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,θ₀ y) v w=γ y (mfderiv PC PC θ₀.symm (θ₀ y) v) (mfderiv PC PC θ₀.symm (θ₀ y) w)) ∧ O.Y j (1,θ₀ y)=σ • deriv (fun t:ℝ=>θ₀ (P.eval t y)) 0)→
 (∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (θ₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)→
 (s∈Icc (0:ℝ) 1) → (center∈Kc) → (ε<δ) → (z∈Window) →
(signedZ z∈C.trueTransitionDomain (.inr j) (.inl (page,p₀))) →
 (0<r z) → ((κ/2)*(r z)^2<η) → (l < -Real.log (r z)) →
 (u z∈θ₀.source) → (signedZ z∈(C.chart (.inr j)).target) → (x z∈(B k).O) → (pts z∈W.room loc) →
 let aPow:=ε^pwr
 (active z).det<0 ∧ 0<stationaryGraphPressure active (slope aPow) z ∧ 0<stationaryGraphPressure active (slope (-aPow)) z ∧
 chartVectorDivergence active (stationaryGraphNormalCoord active (slope aPow)) z≤ -cmin*aPow ∧
 cmin*aPow≤chartVectorDivergence active (stationaryGraphNormalCoord active (slope (-aPow))) z ∧
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=σ ∧ ∀i:Ix3,Jac z 0 i.succ=0

/-- Both endpoints and all four coordinate derivatives belong to the same installed field. -/
def ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,J i)
 [ChartedSpace Ω (Y j.1)] (k:Y j.1)(J₀:ℝ→ℝ×Y j.1→M)(κ σ l η:ℝ)(P:StationaryFlow (Y j.1))
 (T₀:ℝ)(B:∀m:Y j.1,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y j.1→ℝ×ℝ×ℝ)
 (scr:Ω→Bil)(V₀:Ω→Ω)(Kc:Set Ω) (Window:Set E):Prop:=
 ∃δ>0,∃bound≥0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
(p₀:Q)(page:Bool)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
(center:Ω)(side T s:ℝ)(signed:|side|=1) {Λ:Type*}[Fintype Λ](R:C30RTod5ActualSameTruncationShellRoster A L Λ){Spar:Set ℝ}
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)(sS:s∈Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (installed:∀m x,book.model m s x=F.producesIntrinsicCaps.writtenModel m s x)
 (kind:F.kind (R.label j)=.nondegenerate)(unitG:F.gapUnits (R.label j)=g)(unitT:F.timeUnits (R.label j)=1)
 (grav:F.κ (R.label j)=κ)(scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
 (low:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)(high:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
 (z:E),
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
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
 let loc:C30RTod5ActualFillRoomIndex Q (Σ i,J i):=.switch j (page,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (signedZ w)
 let Jac:=actualChartJacobian h
 let active:=fun w:E=>(ε⁻¹^2) • ((Jac w).transpose*W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc) (C.chart (W.home loc) (pts w))*Jac w)
 let cap:=fun w:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack w).2
 let H₀:=fun (l:ℝ)(m:Ω)=>let t:=tr (a₀.symm m);actualAngularCapCanonicalFactor l (scr m (V₀ m) (V₀ m)) t.1 t.2.1 t.2.2
 let H₂:=fun (l:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (scr m) (V₀ m) (actualAngularCapJitter l)
 let C₀:=fun (l:ℝ)(m:Ω)(i k:Ix4)=>H₀ l m*((eAxis i 0*eAxis k 1+eAxis i 1*eAxis k 0)/2+H₂ l m (eAxis i 2,eAxis i 3) (eAxis k 2,eAxis k 3))
 let old₀:=actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen center) (actualTwoRatioRindlerShape μ μ⁻¹ κ)
 let cap₀:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape μ μ⁻¹ κ) center ε s
 (ContMDiffOn PC PC ∞ θ₀ θ₀.source)→(ContMDiffOn PC PC ∞ θ₀.symm θ₀.target)→
 (∀y∈θ₀.source,O.Γ j (1,θ₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,θ₀ y) v w=γ y (mfderiv PC PC θ₀.symm (θ₀ y) v) (mfderiv PC PC θ₀.symm (θ₀ y) w)) ∧ O.Y j (1,θ₀ y)=σ • deriv (fun t:ℝ=>θ₀ (P.eval t y)) 0)→
 (∀q:Ω,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (θ₀.symm q)
   let l:=actualAngularCapCanonicalFactor s (m v v) t.1 t.2.1 t.2.2
   F.Γ j (s,q)=l*O.Γ j (1,q) ∧ F.γ j (s,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter s) ∧ F.Y j (s,q)=v)→
 (s∈Icc (0:ℝ) 1) → (center∈Kc) → (ε<δ) → (z∈Window) →
(signedZ z∈C.trueTransitionDomain (.inr j) (.inl (page,p₀))) →
 (0<r z) → ((κ/2)*(r z)^2<η) → (l < -Real.log (r z)) →
 (u z∈θ₀.source) → (signedZ z∈(C.chart (.inr j)).target) → (x z∈(B k).O) → (pts z∈W.room loc) →
 ‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet cap₀ z‖≤bound*ε ∧
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=σ ∧ ∀i:Ix3,Jac z 0 i.succ=0
end
end EMClassification.C30RSeatEnds
