import C30RTod5TheTrueScaledDegeneratePowerBarriersPayBothOriginalRadialMeanCurvatureMarginsR3
import C30RSeatEndsTheSameOpenChargedEndPriceUniformBeforeAnyLateCutTransfersToEveryActuallyInstalledSignedClosedSwitchOfItsUnchangedMarkedInteriorAndHarmonicOuterRosterR6
import C30RSeatEndsTheTrueTemporalInputsAndSymmetricInstalledFourTensorAreRetainedInEveryActualFoliatedMovingCoframeOfTheSameSignedAnnularSwitch
import C30RSeatEndsEveryActualInstalledGraphAtItsOwnLateCutKeepsBothCurvatureMarginsFromTheSameCompactPhysicalFirstJetChamberWithoutIdentifyingDifferentCutCarriers
import C30RTod5TheActualInnerAndOuterRimPacketsDetermineOneCanonicalHeterogeneousAngularAtlasOnTheirOwnLabelsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
def OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val](k:↥c₀.val)
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
    (K:Set (ℝ×Ω))(δ slopePower slopeSize cmin:ℝ):Prop:=
    ∀ [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))(c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀ (σ l η:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (side:ℝ)(ss:side^2=1)(orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L (Option ((edgeComponents R₀.sectionSet)))){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (s:ℝ)(sS:s∈Spar)(sI:s∈Icc (0:ℝ) 1)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (gs:Continuous Γ)(ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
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
  (parameter:∀η:Ω,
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
    (b:Bool)(p₀:C30RBase H)(z:E),
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let E₀:=chartAt Ω k
    let a:=c30rTod5CanonicalTravelSlots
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
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→pts z∈W.room location→
    (r z∈Icc (1/2:ℝ) 1)→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    ε<δ → (axisRead 1 z,chargedGaussianAngleProjection z)∈K →
    let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
    let limiting:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    let slope:=fun (h:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope slopeSize slopePower h (w 1) else 0
    let amplitude:=ε^(1-slopePower)
    (active z).det<0 ∧ 0<stationaryGraphPressure active (slope amplitude) z ∧
      0<stationaryGraphPressure active (slope (-amplitude)) z ∧
      chartVectorDivergence active (stationaryGraphNormalCoord active (slope amplitude)) z≤ -cmin*amplitude ∧
      cmin*amplitude≤chartVectorDivergence active (stationaryGraphNormalCoord active (slope (-amplitude))) z

theorem all_actual_installed_charged_extreme_switches_of_the_same_original_material_cut_keep_positive_pressure_and_both_signed_curvatures_in_their_real_physical_frames
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val](k:↥c₀.val)
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
    (K:Set (ℝ×Ω))(δ δr B₀ a₀ cmb p size:ℝ)(dp:0<δ)(drp:0<δr)(bp:0≤B₀)(ap:0<a₀)(cp:0<cmb)(hp:0<p)(pl:p<1)
    (jprice:OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr K δ B₀)
    (J:Set C30RTod5BarrierFirstJet)(jc:IsCompact J)(jo:J⊆c30rTod5BarrierFirstJetDomain):
    let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ
    let raw:=fun (ε s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Q₀ s)
    let model:ℝ→Cov2:=fun s=>originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    let slope:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope size p a (w 1) else 0
    (∀ε∈Ioo (0:ℝ) δr,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,DifferentiableAt ℝ (raw ε s) z)→
    (∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,∀a∈Icc (0:ℝ) a₀,
      (model s z).transpose=model s z ∧ DifferentiableAt ℝ (model s) z ∧
      (∀h∈Icc (-a) a,DifferentiableAt ℝ (slope h) z ∧ c30rTod5NativeBarrierFirstJetOf (model s) (slope h) z∈J) ∧
      chartVectorDivergence (model s) (stationaryGraphNormalCoord (model s) (slope a)) z≤ -cmb*a ∧
      cmb*a≤chartVectorDivergence (model s) (stationaryGraphNormalCoord (model s) (slope (-a))) z)→
     ∃η>0,OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr K η p size (cmb/2):=by
   intro π X raw model slope regular mdl
   obtain ⟨δm,ηp,changeMean⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts
     J jc jo (1-p) cmb B₀ (by linarith) (by linarith) cp bp
   have powAt:ContinuousAt (fun e:ℝ=>e^(1-p)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
   have small₀:(0:ℝ)^(1-p)<a₀:=by rwa [Real.zero_rpow (by linarith : 1-p≠0)]
   obtain ⟨r₀,rp,rsmall⟩:=Metric.eventually_nhds_iff.mp (powAt.eventually (gt_mem_nhds small₀))
   refine ⟨min (min (min δm δ) δr) r₀,lt_min (lt_min (lt_min ηp dp) drp) rp,?_⟩
   intro inst N e c p_ θ φ D L A dom read i₂ j σ l η sign invP invΦ comm flight event g gp shape side ss orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z
   intro C ε E₀ a β r y h Z Xloc B W location pts Jac pos pull ep launch ang tar room band late small ed hz active limiting slopeAt amplitude
   letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
   letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
   have receipt:=the_full_first_jet_of_the_actual_installed_extreme_switch_on_both_pages_of_its_closed_ratio_cut_is_exactly_the_genuine_nonlinear_ADM_interpolation_of_its_original_physical_field_and_its_parameterized_canonical_cap N Q₀ e c p_ θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small

   have edδ:ε<δ:=(lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ed).1).1).2
   have edη:ε<δm:=(lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ed).1).1).1
   have eδ:ε∈Ioo (0:ℝ) δr:=⟨ep,(lt_min_iff.mp (lt_min_iff.mp ed).1).2⟩
   have dist₀:dist ε 0<r₀:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos ep] using (lt_min_iff.mp ed).2
   have amp:amplitude∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos ep _).le,(rsmall dist₀).le⟩
   have jetPrice:‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet limiting z‖≤B₀*ε:=
     jprice N e c p_ θ D L A dom read i₂ σ l η sign invP invΦ comm flight event g gp shape side ss orient R O F s sS sI kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small edδ hz
   obtain ⟨area,rawRead,modelRead,_⟩:=the_actual_room_book_of_the_installed_original_double_pays_all_three_written_extreme_switch_germs_and_the_whole_true_coordinate_cocycle_on_either_closed_transition_page N Q₀ e c p_ θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
   obtain ⟨inRoom,unit,t0,trow⟩:=area.self_of_nhds
   have kindW:W.kind location=.switch (R.label j):=rfl
   obtain ⟨rg,mg,sy⟩:=the_true_receiving_switch_has_temporal_raw_and_model_matrices_and_the_actual_installed_tensor_is_symmetric_in_its_original_rescaled_foliated_coframe W location (R.label j) kindW s sS (pts z) inRoom (Jac z) unit t0 trow
   have rawOK:raw ε s z∈genuineTemporalTerminalMatrixRoom:=by
     have hr₀:pull (W.G location s) z=raw ε s z:=rawRead.self_of_nhds
     rw [←hr₀];exact rg
   have modelOK:model s z∈genuineTemporalTerminalMatrixRoom:=by
     have hm₀:pull (W.M location s) z=model s z:=modelRead.self_of_nhds
     rw [←hm₀];exact mg
   obtain ⟨mSym,mDiff,slopes,minus,plus⟩:=mdl s sI z hz amplitude amp
   let χ:=originalPhysicalRatioCutoffProfile false
   have cd:DifferentiableAt ℝ χ z:=by
     change DifferentiableAt ℝ (fun u:E=>Real.smoothTransition (2*(1-(axisRead 1) u))) z
     have sd:ContDiff ℝ ∞ (fun u:E=>Real.smoothTransition (2*(1-(axisRead 1) u))):=Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (axisRead 1).contDiff))
     exact sd.differentiable (by simp) z
   let u:=fun w:E=>(raw ε s w,model s w,χ w)
   have ud:DifferentiableAt ℝ u z:=(regular ε eδ s sI z hz).prodMk (mDiff.prodMk cd)
   have inside:u z∈genuineTemporalTerminalSwitchRoom:=⟨rawOK,modelOK,mem_univ _⟩
   obtain ⟨_,oo,smo,_⟩:=the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
   have actDiff:DifferentiableAt ℝ active z:=(((smo.contDiffAt (oo.mem_nhds inside)).differentiableAt (by simp)).comp z ud).congr_of_eventuallyEq receipt.1
   have sym:Matrix.transpose (active z)=active z:=sy
   have pa:=slopes amplitude ⟨neg_le_self amp.1,le_rfl⟩
   have ma:=slopes (-amplitude) ⟨le_rfl,neg_le_self amp.1⟩
   have down:=changeMean ε ⟨ep,edη⟩ active limiting (slopeAt amplitude) z actDiff mDiff pa.1 sym mSym pa.2 jetPrice
   have ups:=changeMean ε ⟨ep,edη⟩ active limiting (slopeAt (-amplitude)) z actDiff mDiff ma.1 sym mSym ma.2 jetPrice
   exact ⟨down.1,down.2.1,ups.2.1,down.2.2.1 minus,ups.2.2.2 plus⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_actual_installed_charged_extreme_switches_of_the_same_original_material_cut_keep_positive_pressure_and_both_signed_curvatures_in_their_real_physical_frames
