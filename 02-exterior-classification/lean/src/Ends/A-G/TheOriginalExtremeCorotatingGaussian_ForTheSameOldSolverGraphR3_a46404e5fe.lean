import C30RSeatEndsAllFourMaterialReceiversAreActuallySmoothOnAGenuineOpenSpacetimeRegionOfTheVerySameInstalledSwitchAndNotJustAtItsMarkedPointR2
import C30RSeatEndsEachGenuineLocalSwitchRoomDeliversItsActualPowerSignsToAnyReceivingChartOfTheSameInstalledFillingUsingItsOwnExplicitMeasuredTensorR2
import C30RSeatEndsEveryActualInstalledPointOfTheExtremeCanonicalClosedSwitchHasBothTruePowerGraphPressuresAndCurvaturesAndTheFullFirstJetInItsOwnOriginalUnboundedTimeCoordinateR2WithTheActualOpenRadiusR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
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
theorem the_actual_extreme_corotating_component_supplies_on_every_closed_switch_point_of_its_chosen_end_the_old_solvers_true_curvatures_and_two_pressures_of_the_same_unrounded_even_orbit_profile
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (slopePower slopeSize l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun k U d m=>OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d slopePower slopeSize m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B)):
 ∃δ>0,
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
    (b:Bool)(p₀:C30RBase H)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)))(T:ℝ),
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    point∈R.physicalRoom (.switch j (b,p₀))→R.lo (R.label j)≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi (R.label j)→ε<δ→

 T=0→s=1→∀ (oldDefault:Bool×C30RBase H)(terminal:Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)
 (height:ℝ→ℝ)(ρ lo₀ hi₀ offset:ℝ)
 (wait:Real.exp (-((e (some c₀)) point.val.2.val).1)-ρ∈Ioo lo₀ hi₀)
 (hs:ContDiffAt ℝ 2 height (Real.exp (-((e (some c₀)) point.val.2.val).1)-ρ))
 (same:EqOn height (fun arg=>offset+slopeSize*(ρ+arg)^(-slopePower)) (Ioo lo₀ hi₀))
 (solver:C30RTod5SignedFillIndex H (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)),
 point∈((A.closedWrittenDoubleCover.repackNative L).chart solver).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt book oldDefault terminal (e (some c₀)) height ρ point solver:=by
 classical
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=ch₀
 letI:CompactSpace (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=inferInstanceAs (CompactSpace ↥c₀.val)
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_closed_extreme_switch_point_at_any_clock_time_lies_in_a_paid_launch_window_and_reads_the_original_physical_material_radius_and_the_same_doubled_point e θ (some c₀) P Γ gs gpos l η ηp (fun k:↥c₀.val=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   (fun k U d m=>OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d slopePower slopeSize m)
   (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B) uniform
 refine ⟨δ,dp,?_⟩
 intro c p φ D L A dom read i₂ j
 letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
 letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
 intro σ sign invP invΦ comm flight event g gp shape orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ ti iso wr forward back original parameter book installed first last b p₀ point T ε live below above late tZero sOne oldDefault terminal height ρ lo₀ hi₀ offset wait hs same solver sx
 subst s
 subst T
 let s:ℝ:=1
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
 let slope:=fun (h:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope slopeSize slopePower h (w 1) else 0
 let amplitude:=ε^(1-slopePower)
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have bt:β z∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall ang))
 have get:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius (A:=A) (L:=L) σ side g ε l η sign sg gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z ang bt ys tg window.1 deep small
 obtain ⟨_,_,_,_,_,_,_,_,dif,unit,tt,sp⟩:=Filter.Eventually.self_of_nhds get
 have both:=hp N e c p θ D L A dom read i₂ σ l η sign invP invΦ comm flight event g gp shape side sg orient R O F s sS sI kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter book installed first last b p₀ z ep ang ys tg inroom window.1 deep small ep₁ window
 have one:=hj N e c p θ D L A dom read i₂ σ l η sign invP invΦ comm flight event g gp shape side sg orient R O F s sS sI kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter book installed first last b p₀ z ep ang ys tg inroom window.1 deep small ep₂ window
 obtain ⟨det,pP,pM,upper,lower⟩:=both
 have ap:0≤amplitude:=Real.rpow_nonneg ep.le _
 have v:m₀*amplitude≤m*amplitude:=mul_le_mul_of_nonneg_right mm ap
 have upper':chartVectorDivergence active (stationaryGraphNormalCoord active (slope amplitude)) z ≤ -(m₀*amplitude):=
    (show _≤ -(m*amplitude) by simpa only [neg_mul] using upper).trans (neg_le_neg v)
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

 have sigmaCases:σ=1∨σ=-1:=by
   have h0:(σ-1)*(σ+1)=0:=by nlinarith [sign]
   rcases mul_eq_zero.mp h0 with r|r
   · left;linarith
   · right;linarith
 have phaseeq: -(σ*(σ*(a z).1/ε))= -(a z).1/ε:=by
   rcases sigmaCases with h₁|h₁ <;> simp [h₁,neg_div]
 have near:∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ h O:=by
   apply c30r_the_extreme_charged_receiver_has_an_actual_open_four_dimensional_smooth_rechart_on_the_same_true_large_time_window L P flow k (θ j.1 j.2) forward side g ε σ z bt
   change P.eval (-(σ*(σ*(a z).1/ε))) (E₀.symm (β z))∈(θ j.1 j.2).source
   rw [phaseeq];exact ys
 have heightAt:(e j.1) point.val.2.val=(-Real.log r₀,old):=source.trans (congrArg (fun q:↥c₀.val=>(-Real.log r₀,q)) undo)
 have ratioAt:z 1=r₀/ε:=by
   change (a z).2.1=r₀/ε
   simp only [z,ContinuousLinearEquiv.apply_symm_apply]
 have rr0:ε*z 1 =r₀:=by rw [ratioAt];field_simp
 have zp:0<z 1:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) window.1.1
 have positiveR:0<r₀:=by rw [←rr0];exact mul_pos ep zp
 have trueR:ε*z 1=Real.exp (-((e j.1) point.val.2.val).1):=by
   rw [heightAt,neg_neg,Real.exp_log positiveR];exact rr0
 have press:ActualMaterialPowerSignsAt active ε slopeSize slopePower m₀ true z:=
   ⟨pP,pM,upper',v.trans lower⟩
 have er:∀ᶠ w in 𝓝 z,pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=Z w ∧
     (e j.1) (pts w).val.2.val=(-Real.log (ε*w 1),(θ j.1 j.2).symm (L.symm (Z w)).2):=
   germ.mono (fun _ ok=>⟨ok.1,ok.2.1,ok.2.2.2.2.2⟩)
 have t0:(h z) 0=0:=congrArg Prod.fst clock
 have time:∀ᶠ w in 𝓝 z,(ε*σ)*(h w) 0=w 0:=by
   filter_upwards with w
   change (ε*σ)*(actualAxisRepack (h w)).1=w 0
   rw [(slots w).1]
   change (ε*σ)*(σ*w 0/ε)=w 0
   rcases sigmaCases with sg'|sg' <;> rw [sg'] <;> field_simp
 have aligned:ActualMaterialPowerSignsAt (fun w:E=>(1:ℝ)⁻¹^2 • active w) ε slopeSize slopePower m₀ true z:=by
   simpa only [inv_one,one_pow,one_smul] using press
 exact book.the_actual_closed_band_read_in_its_own_true_open_switch_and_then_on_the_same_solver_yields_both_curvature_signs_for_its_one_unrounded_profile
    oldDefault (b,p₀) terminal j (e j.1) point h Z (fun w=>(slots w).2) z height ε ρ lo₀ hi₀ offset slopeSize slopePower σ m₀ ep mp zp sigmaCases true near unit (trueR.symm ▸ wait) (trueR.symm ▸ hs) same _ identify t0 live er time aligned solver sx
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_extreme_corotating_component_supplies_on_every_closed_switch_point_of_its_chosen_end_the_old_solvers_true_curvatures_and_two_pressures_of_the_same_unrounded_even_orbit_profile
