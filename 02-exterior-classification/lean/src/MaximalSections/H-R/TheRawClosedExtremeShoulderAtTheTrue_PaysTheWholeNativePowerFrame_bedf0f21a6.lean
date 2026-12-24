import C30RTod5TheMeasuredClosedExtremeInverseReadsTheExactInstalledPowerFrameOnItsOriginalGermR2
import C30RSeatEndsTheActualOldMetricAndTheOneEndModelWithItsOwnCutoffOnAGenuineSwitchRoomDoNotUseTheOtherInactiveRoomIndices
import C30RTod5TheMeasuredExtremeLaunchAlreadyPaysTheExactNativeDriftOfItsSameClosedShoulderWithoutReprovingTheGeometricJetBook
import C30RTod5TheActualChargedExtremeLaunchSuppliesTheSamePositiveBarrierAndCurvatureToleranceOnEveryTrulyMeasuredPhysicalCutR2
import C30RSeatEndsTheLiteralOldPhysicalRadiusAndItsSameLogarithmicOrbitReadbackAreTheScaledRadialSlotThroughoutAnActualOpenGermOfAnyRealInstalledClosedPointOnEitherPage
import C30RSeatEndsEveryActualClosedPointOfTheExtremePhysicalDoubleAtEveryRealClockValueHasAProvedOriginalGaussianLaunchAndTheLiteralInverseOfItsInstalledSwitchR3
import C30RSeatEndsAllPointwisePhysicalReceivingAndFlightConditionsPersistOnOneTrueOpenGermThroughoutTheClosedNormalizedExtremeSwitchIncludingTheUnroundedBandEndpointsR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
set_option maxHeartbeats 0 in
theorem c30rTod5_each_actual_closed_extreme_switch_at_its_true_stationary_zero_event_has_the_whole_native_power_frame_in_its_original_chart
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun _ _ _ _=>True)
  (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Q₀ A₀ Γ Φ P.eval up tr k (Icc (1/2:ℝ) 1 ×ˢ U) d B ∧
    ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
    let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Q₀ s)
    let ref:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B*ε→(G z).det<0 ∧
        ActualMaterialPowerSignsAt G ε 1 (1/2) m true z)):
 ∃(Fₗ:Finset ↥c₀.val)(δ m₀ B₀:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B₀ ∧
 ∀ (c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀(σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L (Option ((edgeComponents R₀.sectionSet)))){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (s:ℝ)(sS:s∈Spar)(sI:s∈Icc (0:ℝ) 1)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀k:↥c₀.val,∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
        mfderiv PC PC (chartAt Ω k) x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x))
    (forward:ContMDiffOn PC PC ∞ (θ j.1 j.2) (θ j.1 j.2).source)
    (back:ContMDiffOn PC PC ∞ (θ j.1 j.2).symm (θ j.1 j.2).target)
  (original:∀y∈(θ j.1 j.2).source,
    O.Γ j (1,(θ j.1 j.2) y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,(θ j.1 j.2) y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) v) (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) w)) ∧
    O.Y j (1,(θ j.1 j.2) y)=σ • deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t y)) 0 ∧
    O.W j (1,(θ j.1 j.2) y)=σ • mfderiv PC PC (θ j.1 j.2) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))
  (parameter:∀η∈(θ j.1 j.2).target,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr ((θ j.1 j.2).symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))

    (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
    (installed:∀q x,book.model q s x=F.producesIntrinsicCaps.writtenModel q s x)
    (first:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (last:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (fallback:Bool×C30RBase H)(terminal:Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)
    (b:Bool)(p₀:C30RBase H)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H))),
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    point∈R.physicalRoom (.switch j (b,p₀))→R.lo (R.label j)≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi (R.label j)→ε<δ→
    C30RTod5ActualExtremeNonpureEndPowerFrame (X:=D) book fallback terminal j.1 s point:=by
 classical
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=ch₀
 letI:CompactSpace (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=inferInstanceAs (CompactSpace ↥c₀.val)
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_closed_extreme_switch_point_at_any_clock_time_lies_in_a_paid_launch_window_and_reads_the_original_physical_material_radius_and_the_same_doubled_point e θ (some c₀) P Γ gs gpos l η ηp (fun k:↥c₀.val=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   _ _ uniform
 refine ⟨Fₗ,δ,m₀,B₀,dp,mp,bp,?_⟩
 intro c p φ D L A dom read i₂ j
 letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
 letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
 intro σ sign invP invΦ comm flight event g gp shape orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ ti iso wr forward back original parameter book installed first last fallback terminal b p₀ point ε live below above late
 let T:ℝ:=0
 have ll:R.lo (R.label j)=g*(ε/4):=first.trans (by ring)
 have hh:R.hi (R.label j)=g*(3*ε/4):=last.trans (by ring)
 obtain ⟨k,kf,undo,ys,source,clock,tg,identify,_,inroom,window,ang,deep,small,sg,rp,m,rj,J,ep₁,mm,ep₂,Jb,hp,hj⟩:=
   pay c p D L A dom read R i₂ (b,p₀) g σ gp sign shape point T live ll hh below above late
 let C:=A.closedWrittenDoubleCover.repackNative L
 let w₀:=C.chart (.inr j) point
 let ξ:=(L.symm w₀).1
 let old:=(θ j.1 j.2).symm (L.symm w₀).2
 let side:ℝ:=if ξ<0 then -1 else 1
 let r₀:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let E₀:=chartAt Ω k
 let a:=c30rTod5CanonicalTravelSlots
 let z:=a.symm (σ*ε*T,r₀/ε,E₀ (P.eval (σ*T) old))
 let β:=fun w:E=>(a w).2.2
 let r:=fun w:E=>(a w).2.1
 let y:=fun w:E=>P.eval (-(a w).1/ε) (E₀.symm (β w))
 let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
 let Z:=fun w:E=>(actualAxisRepack (h w)).2
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 let B:=book.physicalRoomBook (b,p₀) j
 let W:=B.physicalFilling
 let location:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i):=.switch j (b,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
 let Jac:=actualChartJacobian h
 let pos:=fun w:E=>C.chart (W.home location) (pts w)
 let pull:=fun (U:SpaceModel→Matrix Ix4 Ix4 ℝ) (w:E)=>(Jac w).transpose * U (pos w) * Jac w
 let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
 let limiting:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have bt:β z∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall ang))
 have get:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius (A:=A) (L:=L) σ side g ε l η sign sg gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z ang bt ys tg window.1 deep small
 obtain ⟨_,_,_,_,_,_,_,_,dif,unit,tt,sp⟩:=Filter.Eventually.self_of_nhds get
 obtain ⟨m,mp,cmp⟩:=hj.2
 obtain ⟨rawd,modeld,tests⟩:=cmp ε ⟨ep,ep₂⟩ s sI z window
 have jet:=hj.1 ε ⟨ep,ep₂⟩ s sI z window
 have J0:0≤J:=by
   by_contra! bad
   exact (not_lt_of_ge ((norm_nonneg _).trans jet)) (mul_neg_of_neg_of_pos bad ep)
 obtain ⟨activeS,activeSym,price⟩:=c30rTod5_the_same_true_extreme_shoulder_supplies_its_active_first_jet_and_bound_in_the_material_room_with_no_off_chart_assumption
   N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side sg
   up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter
   book installed first last b p₀ z ep ang ys tg inroom window.1 deep small rawd modeld J J0 jet
 obtain ⟨neg,both⟩:=tests active activeS activeSym price
 have slots(w:E):(actualAxisRepack (h w)).1=σ*(axisRead 0 w)/ε ∧ (actualAxisRepack (h w)).2=Z w:=by
   constructor
   · change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_
     rw [actualAxisRepack.apply_symm_apply] <;> rfl
   · rfl
 have signSide:|side|=1:=by dsimp only [side];split <;> norm_num
 have cz:ContinuousAt Z z:=((actualAxisRepack.continuous.continuousAt.comp (f:=h) dif.continuousAt).snd)
 have rr(w:E):(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4):=by
   dsimp only [Z,h,actualChargedExtremeSignedSwitchInverse]
   simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]
   rfl
 have germ:=each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ e c p θ D L A dom read j g gp shape side signSide Z z cz tg window.1 rr
 have sideN:side≠0:=by
   intro q
   have t:side^2=(0:ℝ)^2:=congrArg (fun x:ℝ=>x^2) q
   exact one_ne_zero ((show (1:ℝ)=side^2 from sg.symm).trans (t.trans (by norm_num)))
 have signedCancel(t d:ℝ):-(σ*(σ*t/d))=(-t)/d:=by
   calc
     _= -(σ^2*(t/d)):=by ring
     _=(-t)/d:=by rw [sign,one_mul,neg_div]
 have sm:∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ h w:=get.mono (fun w h=>by
   have yEq:P.eval (-(σ*(σ*(a w).1/ε))) (E₀.symm (β w))=y w:=
     congrArg (fun t:ℝ=>P.eval t (E₀.symm (β w))) (signedCancel ((a w).1) ε)
   exact (the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
      L σ side g ε sign sideN gp.ne' ep.ne' P flow (θ j.1 j.2) forward back k w h.2.1 (yEq.symm ▸ h.2.2.1)).1)
 obtain ⟨U,sub,Uo,zU⟩:=_root_.mem_nhds_iff.mp sm
 have Us:ContDiffOn ℝ ∞ h U:=fun w hw=>(show ContDiffAt ℝ ∞ h w from sub hw).contDiffWithinAt
 have room:=c30rTod5_the_same_installed_extreme_room_owns_its_three_true_switch_germs_using_only_its_original_angular_target
    N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side sg
    up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter
    book installed first last b p₀ z ep ang ys tg inroom window.1 deep small
 have realEq:active=ᶠ[𝓝 z]fun w=>(Jac w).transpose*(book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) (Z w)*Jac w:=by
   filter_upwards [germ,room.1] with w read hold
   have live:pts w∈R.physicalRoom location:=hold.1
   have eqLocal:=book.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
     (b,p₀) j j (b,p₀) s sS (pts w) live
   have eqGlobal:=book.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
     fallback terminal j (b,p₀) s sS (pts w) live
   have eqTensor:(book.actualWholePhysicalFill (b,p₀) j).actualTensor s (.inr j) (C.chart (.inr j) (pts w))=
        (book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) (C.chart (.inr j) (pts w)):=
     eqLocal.trans eqGlobal.symm
   have atPoint:C.chart (.inr j) (pts w)=Z w:=read.2.1
   change (Jac w).transpose *
       (book.actualWholePhysicalFill (b,p₀) j).actualTensor s (.inr j) (C.chart (.inr j) (pts w)) * Jac w=_
   exact congrArg (fun M:Mat=>(Jac w).transpose*M*Jac w)
     (eqTensor.trans (congrArg (fun x:SpaceModel=>(book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) x) atPoint))
 have here:point∈(C.chart (.inr j)).source:=
   (congrArg (fun x=>x∈(C.chart (.inr j)).source) identify).mp germ.self_of_nhds.1
 exact c30rTod5_the_actual_closed_switch_inverse_supplies_the_original_nonpure_power_frame_on_its_same_physical_log_germ
   (X:=D) book fallback terminal j.1 s point (.inr j) active h z ε σ m ep mp
   ((show 0<(1/2:ℝ) by norm_num).trans_le window.1.1) sign here clock unit ⟨U,Uo,zU,Us⟩ realEq
   (fun w=>(slots w).1) (germ.mono (fun _ hr=>congrArg Prod.fst hr.2.2.2.2.2)) both
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_each_actual_closed_extreme_switch_at_its_true_stationary_zero_event_has_the_whole_native_power_frame_in_its_original_chart
