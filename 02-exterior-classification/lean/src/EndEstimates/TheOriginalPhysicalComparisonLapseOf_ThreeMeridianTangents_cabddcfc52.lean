import C30RTod6TheGeometricallyMaximalRecedingOriginalFillingsGiveAllTheirOwnPhysicalNormalsOneActualMeasuredCutAndTheSameSmallOriginalLapseWithoutAnyIndependentNormalOrJetIdentification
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

private theorem tod6_cap_read_normalized_meridian_recovers_the_measured_point (ε:ℝ)(ep:0<ε)(y:Ω)(q:V):
 c30rTod6TrueNormalizedPositiveMeridianLinear ε ((ε*q 0,(y.1+ε*q 1,y.2+ε*q 2))-(0,y))=q:=by
 apply PiLp.ext;intro i;fin_cases i <;>
   simp [c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',
     mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

private theorem tod6_cap_read_annular_clock_derivative_in_original_radius_and_angle
 (κ ε:ℝ)(y:Ω)(h:V→ℝ)(p:P)(e:P):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let C:=fun a:P=>L (a-(0,y))
 DifferentiableAt ℝ h (C p)→
 DifferentiableAt ℝ (fun a:P=>κ*h (C a)) p ∧
 fderiv ℝ (fun a:P=>κ*h (C a)) p e=κ*fderiv ℝ h (C p) (L e):=by
 intro L C hs
 have DC:HasFDerivAt C L p:=by
   have pre:HasFDerivAt (fun a:P=>a-(0,y)) (ContinuousLinearMap.id ℝ P) p:=(hasFDerivAt_id p).sub_const _
   have base:HasFDerivAt C (L.comp (ContinuousLinearMap.id ℝ P)) p:=L.hasFDerivAt.comp p pre
   simpa only [ContinuousLinearMap.comp_id] using base
 have D:HasFDerivAt (fun a:P=>κ*h (C a)) (κ • ((fderiv ℝ h (C p)).comp L)) p:=
   (hs.hasFDerivAt.comp p DC).const_smul κ
 exact ⟨D.differentiableAt,by rw [D.fderiv];rfl⟩


/-- The two time hands have the same hyperbolic graph. The actual stationary generator has signed normal rate σ κ; the physical clock is σ h. Thus the product in the cut and the three tangent lines are unchanged. -/
private theorem physicalRimReceivesTheTrueSignedStationaryFieldIA
 (Q:ActualNormalizedErnstPotentials H)(G:ℝ→Cov2)(δ:ℝ)(δ₀:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (a k).z (a k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ h D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
 ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun j=>x (b j)) atTop (𝓝 p) ∧
 ∀(κ ε rad σ:ℝ),σ^2=1→0<ε→0<rad→(∀j,ε*(x j) 0=rad)→∀(y:Ω)(A:C30RTod6OneClosedPhysicalRimRoom)(e:A.RealHalf),e.s=s₀→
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
 (∀q,F q∈O→0<F q 0→0<F q 1→mfderiv STModel STModel X (F q) (F (c30rTod6TrueRegularBoostField (σ*κ) (velocity q) q))=H.T (X (F q)))→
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
 intro κ ε rad σ squ ep rp fixed y A e es C J t t₀ R r Y w₀ z same jpos X μ ν mp np K₀ raw O W vel F chart AG AU smooth phys good motion xr ex vr Rcut tile sc here foot half xsmall clock factor gravity spin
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
 let time:=fun _:ℝ=>σ*h (C (J p))
 have hand:σ=1 ∨ σ= -1:=by
   have zz:(σ-1)*(σ+1)=0:=by nlinarith only [squ]
   rcases mul_eq_zero.mp zz with z₁|z₂
   · left;linarith only [z₁]
   · right;linarith only [z₂]
 have beta:|σ*κ|≤A.gravity:=by rcases hand with z₁ | z₁ <;> simpa [z₁] using gravity
 have signedTime:|time rad|≤A.boost:=by rcases hand with z₁ | z₁ <;> simpa [time,z₁] using clock
 have cut:Y r 0=actualGraphFaceRadialCoordinate (σ*κ) time rad:=by
   rw [xrad,fixed₀]
   change rad*Real.cosh (κ*h (C (J p)))=rad*Real.cosh ((σ*κ)*(σ*h (C (J p))))
   rw [show (σ*κ)*(σ*h (C (J p)))=κ*h (C (J p)) from calc
         _=σ^2*(κ*h (C (J p))) := by ring
         _=_ := by rw [squ,one_mul]]
 have eqB:EqOn e.b (w₀∘c30rTod6ActualRegularAngularSlots) (ball A.z A.d∩actualGraphFaceHalf):=by
   intro x _;change e.b x=e.b (c30rTod6ActualRegularAngularPoint (c30rTod6ActualRegularAngularSlots x))
   rw [putTrueRegularSlots]
 obtain ⟨a₀,rd,par,ev,sample,last⟩:=c30rTod6_the_same_genuine_positive_radius_events_and_their_original_first_jets_register_the_actual_closed_parameter_rim_sample_including_the_two_physical_endpoint_limits Q A e X μ ν mp np (σ*κ) raw O vel
   (fun j=>s (d (b j))) ss sIn se R r v w₀ rad Rcut tile time points height first vary wd smooth phys good motion zo pa pb xr ex vr eqG eqB sc here foot half xp xsmall cut signedTime factor beta spin
 exact ⟨a₀,v,rd,par,ev,points,height,first,regular,sample,last⟩

/-- Every actual (unsigned or reversed) physical time orientation, including the original normalized stationary vector in the Gaussian chart. -/
theorem c30rTod6_the_same_receding_physical_three_tangents_give_every_original_unit_normal_its_fixed_positive_radius_lapse_in_both_true_stationary_time_orientations
 (Q:ActualNormalizedErnstPotentials H)(G:ℝ→Cov2)(δ:ℝ)(δ₀:0≤δ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (a k).z (a k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ h D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
 ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun j=>x (b j)) atTop (𝓝 p) ∧
 ∀(κ ε rad σ:ℝ),σ^2=1→0<ε→0<rad→(∀j,ε*(x j) 0=rad)→∀(y:Ω)(A:C30RTod6OneClosedPhysicalRimRoom)(e:A.RealHalf),e.s=s₀→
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
 (∀q,F q∈O→0<F q 0→0<F q 1→mfderiv STModel STModel X (F q) (F (c30rTod6TrueRegularBoostField (σ*κ) (velocity q) q))=H.T (X (F q)))→
 ContinuousAt X (F z)→X (F z)∈H.outside→ContinuousAt velocity z→
 ∀Rcut tile:ℝ,e.s∈closedBall A.c tile→Y r∈ball A.z Rcut→c30rTod6TheFootInTheActualFiniteGraphRoom (Y r)∈ball A.z Rcut→
 Rcut≤A.d/2→(Y r) 0≤1→|h (C (J p))|≤A.boost→(c30rGlobalL Q e.s (X (F z)))^(1/3:ℝ)≤A.factor→|κ|≤A.gravity→
 ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤A.spin→
 let Yj:=fun (j:ℕ)(q:P)=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime (t j) q,Y (c30rTod6MovingTrueRindlerSpace (t j) q))
 let xj:=fun j=>X (F (Yj j (J (x (b j)))))
 let Xj:=fun j=>(mfderiv NativeSpaceTimeModel STModel X (F (Yj j (J (x (b j)))))).comp F
 let isUnitAt:=fun (j:ℕ)(m:TVec (xj j))=>c30rGlobalBaseTensor Q (s (d (b j))) (xj j) m m= -1 ∧
   ∀k:P,c30rGlobalBaseTensor Q (s (d (b j))) (xj j) m (Xj j (fderiv ℝ (Yj j) (J (x (b j))) k))=0
 ∃rim:C30RTod6ActualFiniteRimJetExtraction Q,A.Reads rim tile Rcut rad ∧ rim.s₀=e.s ∧ rim.z₀=z ∧
 (∀ᶠ j in atTop,∀m:TVec (xj j),isUnitAt j m→
   (⟨s (d (b j)),xj j,m⟩:C30RTod6OnePhysicalRimObservation M)=rim.sample j ∨
   (⟨s (d (b j)),xj j,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver (rim.sample j)) ∧
 (∀η:ℝ,|c30rTod6OriginalRimObserverLapse Q rim.last|<η→∀ᶠ j in atTop,
   ∀m:TVec (xj j),isUnitAt j m→|-c30rGlobalBaseTensor Q (s (d (b j))) (xj j) m (H.T (xj j))|<η):=by
 obtain ⟨d,s₀,h,dm,hs,st,hc,jets,pde,obs⟩:=physicalRimReceivesTheTrueSignedStationaryFieldIA Q G δ δ₀ s sp u a D cover
 refine ⟨d,s₀,h,dm,hs,st,hc,jets,pde,?_⟩
 intro K kc kd x inside
 obtain ⟨b,p,bm,pk,xlim,make⟩:=obs K kc kd x inside
 have pd:p∈D:=kd pk
 have pi:p∈⋃k:ℕ,ball (a k).z (a k).R:=cover.symm ▸ pd
 obtain ⟨k,hin⟩:=mem_iUnion.mp pi
 have incl:ball (a k).z (a k).R⊆ball (a k).z (2*(a k).R):=ball_subset_ball (by linarith only [(a k).rp])
 have tN:Tendsto (fun j=>d (b j)) atTop atTop:=dm.tendsto_atTop.comp bm.tendsto_atTop
 have rg:∀ᶠ j in atTop,ContDiffAt ℝ 2 (u (d (b j))) (x (b j)):=by
   filter_upwards [tN.eventually_ge_atTop (a k).first, xlim.eventually (isOpen_ball.mem_nhds (incl hin))] with j hj ij
   exact ((a k).regular _ hj).contDiffAt (isOpen_ball.mem_nhds ij)
 refine ⟨b,p,bm,pk,xlim,?_⟩
 intro κ ε rad σ squ ep rp fixed y A e es C J t t₀ R r Y w₀ z same jpos X μ ν mp np K₀ raw O W vel F chart AG AU smooth phys good motion xr ex vr Rcut tile sc here foot half xsmall clock factor gravity spin Yj xj Xj isUnitAt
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
 obtain ⟨rim,v,books,param,event,points,height,first,regular,sample,last⟩:=make κ ε rad σ squ ep rp fixed y A e es same jpos X μ ν mp np K₀ raw O W vel chart AG AU smooth phys good motion xr ex vr Rcut tile sc here foot half xsmall clock factor gravity spin
 have actualClock:∀ᶠ j in atTop,DifferentiableAt ℝ (t j) (J (x (b j))):=by
   filter_upwards [rg] with j hj
   have red:C (J (x (b j)))=x (b j):=tod6_cap_read_normalized_meridian_recovers_the_measured_point ε ep y _
   have du:DifferentiableAt ℝ (u (d (b j))) (C (J (x (b j)))):=red.symm ▸ hj.differentiableAt (by norm_num)
   exact (tod6_cap_read_annular_clock_derivative_in_original_radius_and_angle κ ε y (u (d (b j))) _ 0 du).1
 have actual:∀ᶠ j in atTop,0<(J (x (b j))).1 ∧ DifferentiableAt ℝ (t j) (J (x (b j))) ∧ DifferentiableAt ℝ (v j) (R j) ∧
   ((v j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (J (x (b j)))]c30rTod6MovingTrueRindlerTime (t j):=by
   filter_upwards [actualClock,regular] with j clk re
   exact ⟨(show (J (x (b j))).1=rad from fixed (b j)).symm ▸ rp,clk,re.1.differentiableAt (by norm_num),re.2⟩
 let B:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν e.s
 let C₁:=c30rTod6ActualRegularAngularSlots
 let P₀:=actualGraphVerticalPhysicalSlope (w₀∘C₁)
 let xx:=Y r
 have cap:xx∈closedBall A.z (A.d/2):=mem_closedBall.mpr ((mem_ball.mp here).le.trans half)
 have gr:actualGraphOddExtension e.b=ᶠ[𝓝 xx](w₀∘C₁):=by
   filter_upwards [po.mem_nhds (show xx∈actualGraphFaceHalf from xp)] with q hq
   have qq:0<q 0:=hq
   change (if 0≤q 0 then e.b q else _) = e.b (c30rTod6ActualRegularAngularPoint (C₁ q))
   rw [if_pos qq.le,putTrueRegularSlots]
 let Jet:=actualGraphFullJetDisplay (actualGraphOddExtension e.b) xx
 have je:actualGraphNativeFullJetEvent Jet=z:=by
   change actualAxisRepack.symm (actualGraphOddExtension e.b xx,xx)=actualAxisRepack.symm (e.b xx,xx)
   rw [actualGraphOddExtension,if_pos xp.le]
 have sameSlope(i:Ix3):P₀ z i=Jet.2.2 i:=by
   change (actualGraphFullJetDisplay (w₀∘C₁) (actualAxisRepack (actualAxisRepack.symm (w₀ r,xx))).2).2.2 i=(actualGraphFullJetDisplay (actualGraphOddExtension e.b) xx).2.2 i
   rw [ContinuousLinearEquiv.apply_symm_apply,actualGraph_same_regraph_actual_slope_in_Appendix_axis,actualGraph_same_regraph_actual_slope_in_Appendix_axis,gr.fderiv_eq]
 have press:actualGraphNativeFullJetPressure (A.G e.s) Jet=stationaryGraphPressure B P₀ z:=by
   unfold actualGraphNativeFullJetPressure;rw [je];unfold stationaryGraphPressure;simp only [sameSlope,eqG,B]
 have pr:0<stationaryGraphPressure B P₀ z:=by rw [←press];exact A.pressure.trans_le (e.price xx cap).2
 have comp:=c30rTod6_every_actual_unit_normal_to_the_three_columns_of_the_original_receding_fillings_at_their_own_hyperbolic_events_matches_the_registered_fixed_positive_cut_observer_up_to_its_time_hand Q X μ ν K₀ raw O W chart (fun j=>s (d (b j))) e.s t v (fun j=>J (x (b j))) r w₀ ss sIn se smooth phys good points height first wd actual zw pa pb pr
 have normalAtCut:∀ᶠ j in atTop,∀m:TVec (xj j),isUnitAt j m→
   (⟨s (d (b j)),xj j,m⟩:C30RTod6OnePhysicalRimObservation M)=rim.sample j ∨
   (⟨s (d (b j)),xj j,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver (rim.sample j):=by
   filter_upwards [comp] with j checked
   intro m hm
   rw [sample j]
   exact checked m hm.1 hm.2
 refine ⟨rim,books,param,event,normalAtCut,?_⟩
 intro η reserve
 have limit:Tendsto (fun j=>c30rTod6OriginalRimObserverLapse Q (rim.sample j)) atTop (𝓝 (c30rTod6OriginalRimObserverLapse Q rim.last)):=
   c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
    Q rim.X rim.μ rim.ν rim.k rim.g rim.O rim.velocity rim.s rim.s₀ rim.z rim.z₀ rim.P rim.P₀ rim.sc rim.zc rim.vc rim.jet rim.os rim.hs rim.sn rim.smooth rim.phys rim.center rim.armA rim.armB rim.xreg rim.exterior rim.motion rim.good rim.pressure
 filter_upwards [normalAtCut,limit.abs.eventually_lt_const reserve] with j chk small
 intro m hm
 let o:C30RTod6OnePhysicalRimObservation M:=⟨s (d (b j)),xj j,m⟩
 change |c30rTod6OriginalRimObserverLapse Q o|<η
 rcases chk m hm with plus|minus
 · rw [show o=rim.sample j from plus];exact small
 · rw [show o=c30rTod6FlipTheSameRimObserver (rim.sample j) from minus]
   have flip (u:C30RTod6OnePhysicalRimObservation M):
       |c30rTod6OriginalRimObserverLapse Q (c30rTod6FlipTheSameRimObserver u)|=|c30rTod6OriginalRimObserverLapse Q u|:=by
     change |-c30rGlobalBaseTensor Q u.s u.y (-u.n) (H.T u.y)|=|-c30rGlobalBaseTensor Q u.s u.y u.n (H.T u.y)|
     simp
   rw [flip]
   exact small
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_receding_physical_three_tangents_give_every_original_unit_normal_its_fixed_positive_radius_lapse_in_both_true_stationary_time_orientations
