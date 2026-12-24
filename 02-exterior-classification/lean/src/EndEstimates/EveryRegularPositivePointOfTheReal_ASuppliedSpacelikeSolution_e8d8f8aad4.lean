import C30RTod6TheRegularPositiveHalfOfTheGenuinePuncturedSharpComparisonLimitPaysItsOwnGeometricMaximalGaugeDirectlyFromItsOriginalFullScaledEquationAtEveryPhysicalCut
import C30RTod6TheActualMeasuredPuncturedAnnulusFeedsItsOwnPositiveLimitPointEveryNativePriceOfTheMovingPhysicalComparisonObserverWithoutAnyAssumedSequenceOfNormalsOrClockAngles
import C30RTod6TheSamePuncturedComparisonLimitRetainsTheUniformAngleOfTheOriginalMovingPhysicalTimeObserverAndItsActualPositivePressureOnEveryBufferedAnnulus
import C30RTod6TheMeasuredAnnuliOfOneRealCompactFillingOnTheOriginalPhysicalPositiveEndPayTheirOwnRadiallyInvertibleGeometricLimitOnOneFixedAngularAndParameterRoom
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}
attribute [local irreducible] graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure


private theorem sourcePressureAtEveryActuallyCoveredPuncturedPoint
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sd:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (d:ℕ→ℕ)(co:Tendsto d atTop atTop)(s₀:ℝ)(hs:s₀∈Icc δ 1)(sc:Tendsto (fun n=>s (d n)) atTop (𝓝 s₀))
 (h:V→ℝ)(x:V)(inside:x∈ball a.z (2*a.R))
 (full:Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))):
 |h x|≤a.H ∧ (s₀,actualGraphTiltedRepackImmersion h x)∈a.U ∧
 0<stationaryGraphPressure (G s₀) (actualGraphVerticalPhysicalSlope h) (actualGraphTiltedRepackImmersion h x):=by
 obtain ⟨hb,here,_,det,_,_,_,_,cf,pf,mp,obs⟩:=
   c30rTod6_the_original_measured_annulus_and_its_true_full_jet_limit_supply_the_entire_moving_price_at_the_old_zoom_center_and_the_same_timelike_limit_metric
   G δ s sd u a d co s₀ hs sc h x inside full
 let z:=actualGraphTiltedRepackImmersion h x
 let m:=(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2
 have pr:=c30rTod6_the_true_maximal_height_sequence_retains_its_original_angular_boost_and_strict_pressure_on_its_own_punctured_spacetime_limit
   (fun n=>G (s (d n))) (G s₀) (fun n=>actualGraphVerticalPhysicalSlope (u (d n))) (actualGraphVerticalPhysicalSlope h)
   (fun n=>actualGraphTiltedRepackImmersion (u (d n)) x) z det cf pf m a.L a.M mp a.lp obs
 exact ⟨hb,here,mp.trans_le pr.1⟩

private theorem normalizedMeridianReadAndOriginalSpatialRadiusAreInversesBeforeAnyGeometryIsElaborated
 (ε:ℝ)(ep:0<ε)(y:Ω):
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 (∀a:V,C (J a)=a) ∧ (∀p:P,J (C p)=p) ∧
 ∀r:ℝ,∀x:V,(r/ε) • endUnitAxis 0+((x 1-y.1)/ε) •endUnitAxis 1+((x 2-y.2)/ε) •endUnitAxis 2=C (r,(x 1,x 2)):=by
 intro C J
 constructor
 · intro a;apply PiLp.ext;intro i;fin_cases i <;>
     simp [C,J,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 constructor
 · rintro ⟨r,a,b⟩
   ext <;> simp [J,C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp [ep.ne'] <;> ring
 · intro r x;apply PiLp.ext;intro i;fin_cases i <;> simp [C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,div_eq_mul_inv] <;> ring

private theorem sameSignedCoframeAtTheChosenEvent (K:Cov2)(p:E)(hs:(K p).transpose=K p)(u v:E):
 chartB K p u v=actualFillingPair4 (K p) u v:=by
 rw [chartB_eval,actualFillingPair4]
 simp only [Finset.sum_mul]
 conv_rhs => rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 have swap:K p j i=K p i j:=congrArg (fun g:Matrix Ix4 Ix4 ℝ=>g i j) hs
 rw [swap];ring

private theorem signedTimeSlotIsExactlyTheMetricOnTheFirstCoordinate (K:Cov2)(z:E):
 chartB K z (eAxis 0) (eAxis 0)=K z 0 0:=by
 rw [chartB_eval]; simp [eAxis]

attribute [local irreducible] actualCoordinatePull c30rGlobalSharpTensor c30rTod6OriginalPhysicalPositiveZoom
 c30rTod6TrueScaledRegularPull c30rTod5ActualRegularPositiveFiniteZoom c30rTod6TrueNormalizedPositiveMeridianLinear
 restMassActualNativeSpacetimeTensorPull

set_option diagnostics true in
set_option maxHeartbeats 380000 in
/-- The maximal filling sequence already supplies the true pressure and full
nonstationary equation near every unfilled positive radius. Its smooth limit
therefore has a unit orthogonal zero-mean normal on its actual regular
half-graph, without supplying a second positive solution or its gauge. -/
theorem c30rTod6_every_true_positive_regular_point_of_the_same_measured_maximal_limit_satisfies_the_original_geometric_equation_from_its_actual_compact_filling_equations
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(Q:ℝ→Cov2)(raw W:Opens E)
 (κ μ ν ε δ cap B:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω)(O:Opens Ω)(D:Opens V)
 (s:ℕ→ℝ)(sd:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)(d:ℕ→ℕ)(co:Tendsto d atTop atTop)
 (s₀:ℝ)(hs:s₀∈Icc δ 1)(hf:s₀∈Icc (0:ℝ) 1)(sc:Tendsto (fun n=>s (d n)) atTop (𝓝 s₀))
 (h:V→ℝ)(ρ w:P→ℝ):
 let K:=actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s₀)
 let g:=fun s=>c30rGlobalSharpTensor Qe s
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (g s) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let t:=fun p:P=>κ*h (C p)
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let Up:Set P:=Ioo (0:ℝ) (cap/2)×ˢ(O:Set Ω)
 let foot:=c30rTod6TrueRegularSpatialFoot
 let v:=w∘foot
 let jr:=actualGraphTiltedRepackImmersion v
 let n:=fun x=>stationaryGraphNormalCoord K (actualGraphVerticalPhysicalSlope v) (jr x)
 c30rTod6MeasuredClosedPhysicalChart Q (fun s=>restMassActualNativeSpacetimeTensorPull X (g s)) μ ν raw W→
 EqOn (Q s₀) (restMassActualNativeSpacetimeTensorPull X (g s₀)) (c30rTod6GenuineTwoOpenPositiveAxes raw)→
 MapsTo C U D→ContDiffOn ℝ ∞ h D→
 (∀p∈U,∀l:ℝ,|l|≤B→c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (l,C p)))∈c30rTod6GenuineTwoOpenPositiveAxes raw)→
 (∀x∈D,∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,x∈ball a.z (2*a.R) ∧ a.H=B)→
 (∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h x)))→
 (∀x∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h x)→
 ContDiffOn ℝ ∞ ρ Up→ContDiffOn ℝ ∞ w Up→
 (∀p∈Up,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)))→
 ∀x:V,foot x∈Up→jr x∈W→0<stationaryGraphPressure K (actualGraphVerticalPhysicalSlope v) (jr x) ∧
 chartB K (jr x) (n x) (n x)= -1 ∧ (∀u,chartB K (jr x) (n x) (fderiv ℝ jr x u)=0) ∧
 actualGraphImmersionMaximalGauge K jr n x=0:=by
 intro K g G C t U Up foot v jr n room field maps reg physical cards jets equation ρs ws inv x xp xW

 run_tac Lean.logInfo "HJ checkpoint 0"
 let c₀:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 have cs:ContDiff ℝ ∞ C:=c₀.contDiff.comp (contDiff_id.sub contDiff_const)
 have ts:ContDiffOn ℝ ∞ t U:=contDiffOn_const.mul (reg.comp cs.contDiffOn maps)
 let p:P:=(ρ (foot x),(foot x).2)
 let q:=C p
 have pu:p∈U:=(inv _ xp).1
 have qD:q∈D:=maps pu
 obtain ⟨a,inside,price⟩:=cards q qD

 run_tac Lean.logInfo "HJ checkpoint 1"
 have qt:=sourcePressureAtEveryActuallyCoveredPuncturedPoint G δ s sd u a d co s₀ hs sc h q inside (jets q qD)
 let inc:E→ℝ×E:=fun z=>(s₀,z)
 let Wold:Opens E:=⟨inc⁻¹'a.U,a.openU.preimage (continuous_const.prodMk continuous_id)⟩
 have cI:ContDiff ℝ ∞ inc:=contDiff_const.prodMk contDiff_id
 let j:=actualGraphTiltedRepackImmersion h
 have jo:j q∈Wold:=qt.2.1
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 obtain ⟨JC,CJ,axis⟩:=normalizedMeridianReadAndOriginalSpatialRadiusAreInversesBeforeAnyGeometryIsElaborated ε ep y
 let R:=fun a:V=>(ρ (foot a)/ε) • endUnitAxis 0+((a 1-y.1)/ε) • endUnitAxis 1+((a 2-y.2)/ε) • endUnitAxis 2

 run_tac Lean.logInfo "HJ checkpoint 2"
 have Rq:R x=q:=axis (ρ (foot x)) x
 have hEq:(fun a:V=>t (J a)/κ)=h:=by
   funext a
   change κ*h (C (J a))/κ=h a
   have point:C (J a)=a:=JC a
   rw [point];field_simp [kp.ne']

 run_tac Lean.logInfo "HJ checkpoint 3"
 have fq:Continuous J:=by
   have F:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader.continuous
   have c0:Continuous (fun a:V=>a 0):=continuous_fst.comp F
   have c1:Continuous (fun a:V=>a 1):=continuous_fst.comp (continuous_snd.comp F)
   have c2:Continuous (fun a:V=>a 2):=continuous_snd.comp (continuous_snd.comp F)
   exact (continuous_const.mul c0).prodMk ((continuous_const.add (continuous_const.mul c1)).prodMk (continuous_const.add (continuous_const.mul c2)))
 have jc:ContinuousAt j q:=actualAxisRepack.symm.continuous.continuousAt.comp
   ((reg.contDiffAt (D.isOpen.mem_nhds qD)).continuousAt.prodMk continuousAt_id)

 run_tac Lean.logInfo "HJ checkpoint 4"
 have hW:j⁻¹'(Wold:Set E)∈𝓝 q:=jc.preimage_mem_nhds (Wold.isOpen.mem_nhds jo)
 have jp:J q=p:=CJ p
 have ju:J q∈U:=by rw [jp];exact pu
 have tr:J⁻¹'U∈𝓝 q:=fq.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod O.isOpen).mem_nhds ju)
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (inter_mem (D.isOpen.mem_nhds qD) tr) hW)
 let Eold:Opens V:=⟨ball q r,isOpen_ball⟩
 have qE:R x∈Eold:=Rq ▸ mem_ball_self rp
 have intoJ:MapsTo J Eold U:=fun _ hx=>(sub hx).1.2
 have intoj:MapsTo j Eold Wold:=fun _ hx=>(sub hx).2

 run_tac Lean.logInfo "HJ checkpoint 5"
 have incTyped:MapsTo inc (Wold:Set E) a.U:=fun _ hx=>hx
 have oldS(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>G s₀ z i k) Wold:=by
   have cs:ContDiffOn ℝ ∞ ((fun v:ℝ×E=>G v.1 v.2 i k)∘inc) (Wold:Set E):=(a.gS i k).comp cI.contDiffOn incTyped
   exact cs

 run_tac Lean.logInfo "HJ checkpoint 6"
 obtain ⟨_,joint,metric⟩:=room
 let lift:=c30rTod6LiftAClosedPhysicalParameter s₀
 have gate:c30rTod6ClosedPhysicalClock lift=s₀:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock.2.2.2 _ hf
 let ire:E→ℝ×E:=fun z=>(lift,z)
 have ci:ContDiff ℝ ∞ ire:=contDiff_const.prodMk contDiff_id
 have regS(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>K z i k) W:=by
   let A:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
   have ck:ContDiffOn ℝ ∞ ((fun z:ℝ×E=>A (c30rTod6ClosedPhysicalClock z.1) z.2 i k)∘ire) (W:Set E):=(joint i k).comp ci.contDiffOn (fun _ hx=>hx)
   simpa only [Function.comp_def,ire,gate,A,K] using ck

 run_tac Lean.logInfo "HJ checkpoint 7"
 have metrics:=(metric s₀ hf).2
 obtain ⟨_,time,_,sym,⟨L,lr⟩,_⟩:=metrics _ xW
 have lor:∃L:E≃L[ℝ]E,∀u v,chartB K (jr x) u v=graphMinkowskiPair (L u) (L v):=
   ⟨L,fun u v=>(sameSignedCoframeAtTheChosenEvent K _ sym u v).trans (lr u v)⟩
 have tim:chartB K (jr x) (eAxis 0) (eAxis 0)<0:=by rw [signedTimeSlotIsExactlyTheMetricOnTheFirstCoordinate];exact time

 run_tac Lean.logInfo "HJ checkpoint 8"
 have flight:c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (j (R x)))∈c30rTod6GenuineTwoOpenPositiveAxes raw:=by
   rw [Rq];exact physical p pu _ (qt.1.trans_eq price)
 have pr(a':V)(ha:a'∈Eold):0<stationaryGraphPressure (G s₀) (actualGraphVerticalPhysicalSlope h) (j a'):=by
   have haD:a'∈D:=(sub ha).1.1
   obtain ⟨k,here,_⟩:=cards a' haD
   exact (sourcePressureAtEveryActuallyCoveredPuncturedPoint G δ s sd u k d co s₀ hs sc h a' here (jets a' haD)).2.2

 run_tac Lean.logInfo "HJ checkpoint 9"
 let ROld (f:V→ℝ):Prop:=
   MapsTo (actualGraphTiltedRepackImmersion f) Eold Wold ∧
   c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualGraphTiltedRepackImmersion f (R x)))∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
   (∀a∈Eold,0<stationaryGraphPressure (G s₀) (actualGraphVerticalPhysicalSlope f) (actualGraphTiltedRepackImmersion f a)) ∧
   (∀a∈Eold,c30rTod6SameFinitePhysicalMaximalEquation G s₀ f a)
 have oh:ROld h:=⟨intoj,flight,pr,fun a ha=>equation a (sub ha).1.1⟩
 have ot:ROld (fun a:V=>t (J a)/κ):=(congrArg ROld hEq).mpr oh

 run_tac Lean.logInfo "HJ checkpoint 10"
 let Breg:=c30rTod6TrueScaledRegularPull μ ν (Q s₀)
 have bk:Breg=K:=c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers μ ν (Q s₀)
 let Signed (B:Cov2):Prop:=(∀i k:Ix4,ContDiffOn ℝ ∞ (fun z=>B z i k) W) ∧
   (∀z∈W,(B z).det<0) ∧ (∀z∈W,(B z).transpose=B z) ∧
   (∃L:E≃L[ℝ]E,∀a b,chartB B (jr x) a b=graphMinkowskiPair (L a) (L b)) ∧ chartB B (jr x) (eAxis 0) (eAxis 0)<0
 have st:Signed K:=⟨regS,(fun z hz=>(metrics _ hz).1),(fun z hz=>(metrics _ hz).2.2.2.1),lor,tim⟩
 have sb:Signed Breg:=(congrArg Signed bk).mpr st

 run_tac Lean.logInfo "HJ checkpoint 11"
 let Done (B:Cov2):Prop:=let N:=fun y=>stationaryGraphNormalCoord B (actualGraphVerticalPhysicalSlope v) (jr y)
   0<stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (jr x) ∧ chartB B (jr x) (N x) (N x)= -1 ∧
     (∀a,chartB B (jr x) (N x) (fderiv ℝ jr x a)=0) ∧ actualGraphImmersionMaximalGauge B jr N x=0
 have unDeg(z':E)(hz:z'∈Wold):(G s₀ z').det<0:=a.gN (s₀,z') hz
 have gSym(z':E)(hz:z'∈Wold):(G s₀ z').transpose=G s₀ z':=a.gSym (s₀,z') hz
 have gLor(z':E)(hz:z'∈Wold):∃T:E≃L[ℝ]E,∀u w,chartB (G s₀) z' u w=graphMinkowskiPair (T u) (T w):=a.gLor (s₀,z') hz

 run_tac Lean.logInfo "HJ checkpoint 12"
 have got:Done Breg:=c30rTod6_the_regular_positive_half_of_the_punctured_actual_sharp_comparison_limit_solves_its_own_maximal_gauge_from_the_original_scaled_equation
   Qe s₀ X (Q s₀) μ ν κ ε kp ep y t ρ w O O.isOpen cap Eold Wold W (c30rTod6GenuineTwoOpenPositiveAxes raw) x
   ts ρs ws inv xp qE intoJ ot.1 xW ot.2.1 field oldS unDeg gSym
   gLor sb.1 sb.2.1 sb.2.2.1 sb.2.2.2.1 sb.2.2.2.2 ot.2.2.1 ot.2.2.2

 run_tac Lean.logInfo "HJ checkpoint 13"
 exact (congrArg Done bk).mp got
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_true_positive_regular_point_of_the_same_measured_maximal_limit_satisfies_the_original_geometric_equation_from_its_actual_compact_filling_equations
