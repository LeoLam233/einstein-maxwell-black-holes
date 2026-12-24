import C30RSeatEndsTheSameInstalledPositiveOrdinarySwitchGivesItsEntireCanonicalMetricInOneActualSignedReceivingGermForTheTrueUnequalNormalUnitsAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsTheOriginalPotentialTripletAndTimeGeneratorOnEveryOrdinaryGaussianRoomGiveTheCanonicalMovingRindlerCapOnEverySharedAngularFootByItsRealJacobianR2
import C30RSeatEndsTheActualOrdinaryPositiveGravityGaussianEndPaysBothStrictSignedMeanCurvatureBarriersAndPressuresOfItsFoliatedNonlinearADMSwitchInItsUnequalOriginalNormalUnitsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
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

theorem the_actual_positive_ordinary_Gaussian_end_pays_both_power_barrier_curvatures_and_pressures_on_the_installed_physical_double_in_its_own_signed_time_and_genuine_unequal_normal_units
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
 (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
 (j:Σ i,J i)
 [ChartedSpace Ω (Y j.1)][IsManifold 𝓘(ℝ,Ω) ∞ (Y j.1)] (k:Y j.1)(J₀:ℝ→ℝ×Y j.1→M)(κ σ l η:ℝ)(kp:0<κ)(σg:σ^2=1)
 (P:StationaryFlow (Y j.1))(flow:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun u:ℝ×Y j.1=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (T₀:ℝ)(B:∀i:Y j.1,ActualNativeGaussianFermiWriter H J₀ κ T₀ i)(Wg:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe N (B i))
 (γ:∀y:Y j.1,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y j.1→ℝ×ℝ×ℝ)
 (isom:∀t x u v,γ (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=γ x u v)
 (ti:∀t y,tr (P.eval t y)=tr y)
 (scr:Ω→Bil)(V₀:Ω→Ω)(room Kc:Set Ω)(op:IsOpen room)(kc:IsCompact Kc)(kt:Kc⊆room)
 (admit:∀m∈room,m∈(chartAt Ω k).target ∧ (chartAt Ω k).symm m∈(Wg k).near)
 (originalFoot:∀m∈room,let a:=chartAt Ω k;let y:=a.symm m;let b:=chartAt Ω y;let D:=fderiv ℝ (b∘a.symm) m
   let z₀:=c30rTod5LiftArmScreen (b y);let g₀:=c30rTod5GenuineMixedLimitingAngularGram (B y).G (b y)
   tr y=((Wg y).electric z₀,(Wg y).magnetic z₀,(Wg y).twist z₀) ∧
   (∀v w:Ω,scr m v w=g₀ (D v) (D w)) ∧ D (V₀ m)=physicalSharpArmAxis ((Wg y).vel z₀))
 (gram:∀m∈room,let a:=chartAt Ω k
   (∀v w:Ω,scr m v w=γ (a.symm m) (mfderiv PC PC a.symm m v) (mfderiv PC PC a.symm m w)) ∧
    (∀v w:Ω,scr m v w=scr m w v) ∧ V₀ m=σ • deriv (fun t:ℝ=>a (P.eval t (a.symm m))) 0)
 (b pwr:ℝ)(bp:0<b)(pp:0<pwr)(pl:pwr<1)(Window:Set E)(compact:IsCompact Window)
 (window:∀z∈Window,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω)):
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
 ContDiffAt ℝ ∞ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=σ ∧ ∀i:Ix3,Jac z 0 i.succ=0:=by
 intro slope
 let χ:=originalPhysicalRatioCutoffProfile false
 have χs:ContDiff ℝ ∞ χ:=(original_physical_ratio_cutoff_is_smooth_with_a_single_compact_bound_for_all_its_values_and_scaled_first_derivatives false Window compact).1
 let μ:=Real.sqrt (κ/2)
 have mp:0<μ:=Real.sqrt_pos.2 (half_pos kp)
 have wpos:∀z∈Window,0<axisRead 1 z:=by intro z hz;change 0<z 1;linarith only [(window z hz).1.1]
 have ww:∀z∈Window,z 1∈Icc (1/2:ℝ) 2 ∧ (z 2,z 3)=(0:Ω):=by intro z hz;exact ⟨⟨(window z hz).1.1,(window z hz).1.2.trans (by norm_num)⟩,(window z hz).2⟩
 obtain ⟨δ,dp,cmin,cp,price⟩:=the_actual_nonlinear_ADM_interpolation_of_the_true_ordinary_gaussian_on_its_physical_unequal_rindler_axes_carries_both_uniform_power_graph_barriers_with_one_threshold_for_all_actual_deep_cuts H N Qe J₀ κ T₀ B Wg k Window compact wpos μ μ⁻¹ mp (inv_pos.mpr mp) room Kc op kc kt admit kp b pwr bp pp pl ww χ χs
 refine ⟨δ,dp,cmin,cp,?_⟩
 intro c p φ D L A dom read native p₀ page g gp shape center side T s signed Λ _ R Spar O F sS book installed kind unitG unitT grav scale low high z C ε mu r t a u signedZ q x a₀ θ₀ h raw win W loc pts Jac active cap H₀ H₂ C₀ old₀ cap₀ yf yr original par ss cc ed zw tt rr sm ll uy zz xx whereZ amp
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have ir:a z∈room:=by change center+ε • (axisRead 2 z,axisRead 3 z)∈room;rw [show (axisRead 2 z,axisRead 3 z)=(0:Ω) from (window z zw).2,smul_zero,add_zero];exact kt cc
 have ac:Continuous a:=continuous_const.add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have res:=the_original_positive_ordinary_Gaussian_writer_pays_the_exact_installed_physical_double_metric_in_its_true_unequal_Rindler_radial_units_and_its_own_oriented_stationary_time N Qe e c p θ D L A dom read native j p₀ page g gp shape k J₀ κ σ l η kp σg P flow flight event T₀ (B k) center side T s signed R O F sS book installed kind unitG unitT grav scale low high γ tr isom ti scr V₀ room op z yf yr original par gram ir (admit _ ir).1 tt (window z zw).1 rr sm ll uy zz xx whereZ
 let qaxis:=fun m:Ω=>(Wg k).g s (c30rTod5LiftArmScreen m)
 let exactCap:=fun w:E=>c30rTod5RindlerStationaryPhysicalMatrix (2*μ*μ⁻¹*qaxis (a w) 0 1) (κ*w 1) (actualRindlerAngularBlock (qaxis (a w))) 0
 have same:cap₀=ᶠ[𝓝 z]exactCap:=by
   filter_upwards [ac.continuousAt (op.mem_nhds ir)] with w hw
   let m:=a w
   obtain ⟨τ₀,g₀,X₀⟩:=originalFoot m hw
   obtain ⟨coef,shape⟩:=the_original_ordinary_angular_screen_and_stationary_velocity_on_the_shared_true_Gaussian_foot_determine_the_literal_transformed_tensor_at_every_parameter_in_the_same_receiving_chart H N Qe J₀ κ T₀ B Wg k m (admit _ hw).1 (scr m) (V₀ m) (tr (a₀.symm m)) s ss (admit _ hw).2 τ₀ g₀ X₀
   have eq:qaxis m=C₀ s m:=funext (fun k=>funext (fun l=>coef k l))
   let D':=normalizedRindlerShapeJacobian (actualTwoRatioRindlerShape μ μ⁻¹ κ) w
   let pull (G:Matrix Ix4 Ix4 ℝ):Matrix Ix4 Ix4 ℝ:=D'.transpose*G*D'
   have pEq:pull (C₀ s m)=pull (qaxis m):=congrArg pull eq.symm
   exact pEq.trans (shape μ μ⁻¹ κ w)
 have mix:active=ᶠ[𝓝 z](fun w=>c30rTod5GenuineNativeTemporalCutoff (old₀ w) (exactCap w) (χ w)):=by
    filter_upwards [res.1,same] with w hw eq;exact hw.trans (congrArg (fun m=>c30rTod5GenuineNativeTemporalCutoff (old₀ w) m (χ w)) eq)
 have safe:exactCap z∈genuineTemporalTerminalMatrixRoom:=same.self_of_nhds ▸ res.2.2.1
 have answer:=price s ss center cc ε ⟨ep,ed⟩ z zw active mix res.2.1 safe res.2.2.2.1
 exact ⟨answer.1,answer.2.1,answer.2.2.1,answer.2.2.2.1,answer.2.2.2.2,res.2.2.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_ordinary_Gaussian_end_pays_both_power_barrier_curvatures_and_pressures_on_the_installed_physical_double_in_its_own_signed_time_and_genuine_unequal_normal_units
