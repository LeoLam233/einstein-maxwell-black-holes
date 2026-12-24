import C30RTod6BothTrueNullRulersOfThePuncturedSharpMetricGiveTheActualNonlinearRindlerToRegularWriterAnAmbientIsometryOnItsEntirePhysicalPositiveGerm
import C30RTod6TheOriginalRecedingGeometricallyMaximalFillingsThemselvesSupplyAllRegularObservationGermsAndFirstJetsOfTheSamePositiveSphereFromTwoDerivativesOnTheirUnchangedAnnuli
import C30RTod6TheActualPositiveOriginalObserverSamplesAndTheirThreeMeasuredMovingFirstJetsReallyRegisterOnTheClosedEndpointMaterialCoverWithoutAnyOutsidePhysicalParameter
import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private def putRegularSlots:P→L[ℝ]V:=
 (ContinuousLinearMap.fst ℝ ℝ Ω).smulRight (endUnitAxis 0)+
 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (endUnitAxis 1)+
 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (endUnitAxis 2)

private theorem trueRegularPointSlotZero(p:P):(c30rTod6ActualRegularAngularPoint p) 0=p.1:=by
 simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]

private theorem putTrueRegularSlots (p:V):
 c30rTod6ActualRegularAngularPoint (c30rTod6ActualRegularAngularSlots p)=p:=by
 apply PiLp.ext; intro i
 fin_cases i <;> simp [c30rTod6ActualRegularAngularPoint,c30rTod6ActualRegularAngularSlots,endUnitAxis]

private theorem theGenuineHyperbolicSampleIsInItsOwnPhysicalPositiveWedge (μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (t w:P→ℝ)(p:P)(hp:0<p.1)
 (same:w (c30rTod6MovingTrueRindlerSpace t p)=c30rTod6MovingTrueRindlerTime t p):
 let r:=c30rTod6MovingTrueRindlerSpace t p
 let z:=actualAxisRepack.symm (w r,c30rTod6ActualRegularAngularPoint r)
 let F:=c30rTod6PhysicalNullRelabel μ ν
 0<F z 0 ∧ 0<F z 1:=by
 intro r z F
 have zt:z 0=p.1*Real.sinh (t p):=same
 have zr:z 1=p.1*Real.cosh (t p):=trueRegularPointSlotZero r
 have A:F z 0=(z 0+z 1)*μ:=by
   simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring
 have B:F z 1=(z 1-z 0)*ν:=by
   simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring
 have plus:Real.sinh (t p)+Real.cosh (t p)=Real.exp (t p):=by rw [Real.sinh_eq,Real.cosh_eq];ring
 have minus:Real.cosh (t p)-Real.sinh (t p)=Real.exp (-(t p)):=by rw [Real.sinh_eq,Real.cosh_eq];ring
 rw [A,B,zt,zr,←mul_add,←mul_sub,plus,minus]
 exact ⟨mul_pos (mul_pos hp (Real.exp_pos _)) mp,mul_pos (mul_pos hp (Real.exp_pos _)) np⟩

/-- Start with the native geometric equations/angle measurements on the
unaltered filling annuli, *not* any registered observer or convergent
regular slope. At any genuinely fixed positive comparison radius the
same subsequence determines the physical regular event, its three
measured derivatives and the actual observer in the compactness book.
The limiting signed graph is the one carried in that very book entry. -/
theorem c30rTod6_the_measured_original_receding_maximal_fillings_at_a_fixed_positive_comparison_radius_select_their_actual_registered_observers_with_their_own_three_first_jets_on_the_same_closed_parameter_room
 (Q:ActualNormalizedErnstPotentials H)(G:ℝ→Cov2)(δ:ℝ)(δ₀:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (a k).z (a k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ h D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
 ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun j=>x (b j)) atTop (𝓝 p) ∧
 ∀(κ ε rad:ℝ),0<ε→0<rad→(∀j,ε*(x j) 0=rad)→∀(y:Ω)(A:C30RTod6OneClosedPhysicalRimRoom)(e:A.RealHalf),e.s=s₀→
 let C:=fun q:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (q-(0,y))
 let J:=fun q:V=>(ε*q 0,(y.1+ε*q 1,y.2+ε*q 2))
 let t:=fun j (q:P)=>κ*u (d (b j)) (C q)
 let t₀:=fun q:P=>κ*h (C q)
 let R:=fun j=>c30rTod6MovingTrueRindlerSpace (t j) (J (x (b j)))
 let r:=c30rTod6MovingTrueRindlerSpace t₀ (J p)
 let Y:=c30rTod6ActualRegularAngularPoint
 let w₀:=fun q:P=>e.b (Y q)
 let z:=actualAxisRepack.symm (w₀ r,Y r)
 ((w₀∘c30rTod6MovingTrueRindlerSpace t₀)=ᶠ[𝓝 (J p)]c30rTod6MovingTrueRindlerTime t₀)→
 0<deriv (fun l:ℝ=>l*Real.cosh (t₀ (l,(J p).2))) (J p).1→
 ∀(X:E→M)(μ ν:ℝ),0<μ→0<ν→∀(K₀ raw:ℝ→Cov2)(O W:Opens E)(velocity:E→Ω),
 let F:=c30rTod6PhysicalNullRelabel μ ν
 c30rTod6MeasuredClosedPhysicalChart K₀ (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) μ ν O W→
 A.G=(fun s=>actualCoordinatePull F (K₀ s))→A.U=(Icc (0:ℝ) 1)×ˢ(W:Set E)→
 (∀s∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>raw q.1 q.2 i j) (s,v))→
 (∀s∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→ raw s v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) v)→
 (∀s∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→0<c30rGlobalL Q s (X v))→
 (∀q,F q∈O→0<F q 0→0<F q 1→mfderiv STModel STModel X (F q) (F (c30rTod6TrueRegularBoostField κ (velocity q) q))=H.T (X (F q)))→
 ContinuousAt X (F z)→X (F z)∈H.outside→ContinuousAt velocity z→
 ∀Rcut tile:ℝ,e.s∈closedBall A.c tile→Y r∈ball A.z Rcut→c30rTod6TheFootInTheActualFiniteGraphRoom (Y r)∈ball A.z Rcut→
 Rcut≤A.d/2→(Y r) 0≤1→|h (C (J p))|≤A.boost→(c30rGlobalL Q e.s (X (F z)))^(1/3:ℝ)≤A.factor→|κ|≤A.gravity→
 ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤A.spin→
 ∃(a:C30RTod6ActualFiniteRimJetExtraction Q)(v:ℕ→P→ℝ), A.Reads a tile Rcut rad ∧
  a.s₀=e.s ∧ a.z₀=z ∧
  Tendsto R atTop (𝓝 r) ∧ Tendsto (fun j=>v j (R j)) atTop (𝓝 (w₀ r)) ∧
  (∀k:P,Tendsto (fun j=>fderiv ℝ (v j) (R j) k) atTop (𝓝 (fderiv ℝ w₀ r k))) ∧
  (∀ᶠ j in atTop,ContDiffAt ℝ 2 (v j) (R j) ∧ ((v j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (J (x (b j)))]c30rTod6MovingTrueRindlerTime (t j)) ∧
  (∀j,a.sample j=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν (s (d (b j)))
    (actualAxisRepack.symm (v j (R j),Y (R j))) (actualGraphVerticalPhysicalSlope (v j∘c30rTod6ActualRegularAngularSlots))) ∧
   a.last=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν e.s z (actualGraphVerticalPhysicalSlope (actualGraphOddExtension e.b)):=by
 obtain ⟨d,s₀,h,dm,hs,st,hc,jets,pde,obs⟩:=c30rTod6_the_actual_receding_geometrically_maximal_fillings_supply_their_own_regular_observation_germs_and_all_first_jets_on_every_moving_true_positive_comparison_sphere G δ s sp u a D cover
 refine ⟨d,s₀,h,dm,hs,st,hc,jets,pde,?_⟩
 intro K kc kd x inside
 obtain ⟨b,p,bm,pk,xlim,make⟩:=obs K kc kd x inside
 refine ⟨b,p,bm,pk,xlim,?_⟩
 intro κ ε rad ep rp fixed y A e es C J t t₀ R r Y w₀ z same jpos X μ ν mp np K₀ raw O W vel F chart AG AU smooth phys good motion xr ex vr Rcut tile sc here foot half xsmall clock factor gravity spin
 have sIn:e.s∈Icc (0:ℝ) 1:=by rw [es];exact ⟨δ₀.trans hs.1,hs.2⟩
 have ss:Tendsto (fun j=>s (d (b j))) atTop (𝓝 e.s):=by rw [es];exact st.comp bm.tendsto_atTop
 have se:∀ᶠ j in atTop,s (d (b j))∈Icc (0:ℝ) 1:=Filter.Eventually.of_forall (fun j=>⟨δ₀.trans (sp _).1,(sp _).2⟩)
 have c₀:Continuous (fun x:V=>x 0):=PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0
 have fx:Tendsto (fun j=>ε*(x (b j)) 0) atTop (𝓝 (ε*p 0)):=tendsto_const_nhds.mul (c₀.continuousAt.tendsto.comp xlim)
 have also:Tendsto (fun j=>ε*(x (b j)) 0) atTop (𝓝 rad):=by
   have c:Tendsto (fun _ :ℕ=>rad) atTop (𝓝 rad):=tendsto_const_nhds
   exact c.congr (fun j=>(fixed (b j)).symm)
 have fixed₀:(J p).1=rad:=tendsto_nhds_unique fx also
 have jp:0<(J p).1:=fixed₀.symm ▸ rp
 have xrad:Y r 0=(J p).1*Real.cosh (t₀ (J p)):=trueRegularPointSlotZero r
 have xp:0<Y r 0:=xrad.symm ▸ mul_pos jp (Real.cosh_pos _)
 have xb:Y r∈ball A.z A.d:=ball_subset_ball (half.trans (half_le_self A.radpos.le)) here
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have be:DifferentiableAt ℝ e.b (Y r):=(e.posSmooth.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨xb,xp⟩)).differentiableAt (by simp)
 have yd:DifferentiableAt ℝ Y r:=putRegularSlots.differentiableAt
 have wd:DifferentiableAt ℝ w₀ r:=be.comp _ yd
 obtain ⟨v,regular,points,height,first⟩:=make κ ε ep y w₀ wd same jpos
 have vary:∀ᶠ j in atTop,DifferentiableAt ℝ (v j) (R j):=regular.mono (fun _ h=>h.1.differentiableAt (by norm_num))
 have cls:=e.event (Y r) xb
 have cls':(e.s,actualGraphFaceJetSpacetime (actualGraphOddJet e.b (Y r)))∈(Icc (0:ℝ) 1)×ˢ(W:Set E):=
   (congrArg (fun U:Set (ℝ×E)=>(e.s,actualGraphFaceJetSpacetime (actualGraphOddJet e.b (Y r)))∈U) AU).mp cls
 have zw:z∈W:=by
   have old:actualAxisRepack.symm (actualGraphOddExtension e.b (Y r),Y r)∈W:=cls'.2
   simpa only [actualGraphOddExtension,if_pos xp.le] using old
 have zo:F z∈O:=chart.1 zw
 obtain ⟨pa,pb⟩:=theGenuineHyperbolicSampleIsInItsOwnPhysicalPositiveWedge μ ν mp np t₀ w₀ (J p) jp same.self_of_nhds
 have eqG:A.G e.s z=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν e.s z:=by
   apply (congrArg (fun L:ℝ→Cov2=>L e.s z) AG).trans
   change actualCoordinatePull F (K₀ e.s) z=c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q e.s)) z
   rw [c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers]
   exact ((chart.2.2 e.s sIn).2 z zw).2.2.2.2.2 pa pb
 let time:=fun _:ℝ=>h (C (J p))
 have cut:Y r 0=actualGraphFaceRadialCoordinate κ time rad:=by
   rw [xrad,fixed₀];rfl
 have eqB:EqOn e.b (w₀∘c30rTod6ActualRegularAngularSlots) (ball A.z A.d∩actualGraphFaceHalf):=by
   intro x _;change e.b x=e.b (c30rTod6ActualRegularAngularPoint (c30rTod6ActualRegularAngularSlots x))
   rw [putTrueRegularSlots]
 obtain ⟨a₀,rd,par,ev,sample,last⟩:=c30rTod6_the_same_genuine_positive_radius_events_and_their_original_first_jets_register_the_actual_closed_parameter_rim_sample_including_the_two_physical_endpoint_limits Q A e X μ ν mp np κ raw O vel
   (fun j=>s (d (b j))) ss sIn se R r v w₀ rad Rcut tile time points height first vary wd smooth phys good motion zo pa pb xr ex vr eqG eqB sc here foot half xp xsmall cut clock factor gravity spin
 exact ⟨a₀,v,rd,par,ev,points,height,first,regular,sample,last⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_measured_original_receding_maximal_fillings_at_a_fixed_positive_comparison_radius_select_their_actual_registered_observers_with_their_own_three_first_jets_on_the_same_closed_parameter_room
