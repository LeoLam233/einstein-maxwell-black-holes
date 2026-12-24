import C30RTod6TheOneActualPositiveGravityCapAtEachSharpParameterHasBothStrictPowerCurvaturesAndPositivePressuresInItsOwnNativeSignedTerminalChart
import C30RTod5TheActualSolvedFillingReceivesTheSamePhysicalBarrierPressureAndCurvatureInItsOwnNativeChartFromAnyTrueTerminalOrOriginalRoomR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
local notation "Ang"=>ℝ×ℝ
local notation "E"=>SpaceTimeModel
variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ang}
 {L:(ℝ×Ang)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}

set_option maxHeartbeats 0 in
private theorem ownOpenPowerComparisonFromTheSameActualBand6
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (band:Set ℝ)(P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (old:Bool×C30RBase H)(terminal j:T)(s:ℝ)(hs:s∈band)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (kind:P.kind (R.label j)=.nondegenerate)(clock:P.timeUnits (R.label j)=1)
    (r₀:ℝ)(h q:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-r₀) r₀))
    (x:ActualFillingDouble d)(pure:x∈R.physicalRoom (.cap j)):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let l:=P.gapUnits (R.label j)
    let F:=c30rTod5OldPureCapExactRadiusRechart L l (P.gapUnitsPos (R.label j)).ne'
    let G:Cov2:=fun w=>(W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) (actualAxisRepack w).2
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) r
    let Γ:=fun θ:Ang=>P.Γ j (s,θ)
    let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ang=>P.γ j (s,θ))
    let Y:=fun θ:Ang=>P.Y j (s,θ)
    let y:=C.chart (.inr j) x
    let z:=F.symm (actualAxisRepack.symm (0,y))
    (z 1∈Ioo (-r₀) r₀)→
    (∀ r∈Ioo (-r₀) r₀,0<S r ∧
      0<1-(P.κ (R.label j)*S r)^2*(deriv h r)^2 ∧
        (P.κ (R.label j)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (R.label j)*S r)^2*(deriv h r)^2)=q r ∧ deriv q r<0)→
    (∀θ∈Prod.snd '' (A.terminal j).target,
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ Y θ ∧ fderiv ℝ Γ θ (Y θ)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) θ=0)→
    let f (σ:ℝ) (y:SpaceModel):ℝ:=σ*h ((L.symm y).1/l)
    let p (σ:ℝ):GraphSlopeField:=c30rHeightSlope (f σ)
    0<stationaryGraphPressure G (p 1) (actualAxisRepack.symm (0,y)) ∧
    0<stationaryGraphPressure G (p (-1)) (actualAxisRepack.symm (0,y)) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p 1)) (actualAxisRepack.symm (0,y))<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p (-1))) (actualAxisRepack.symm (0,y)):=by
  classical
  intro C l F G S Γ γ Y y z zz rad ang f p
  let PS:SpaceTimeModel→L[ℝ]SpaceModel:=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let O:Set SpaceTimeModel:=PS ⁻¹' (C.chart (.inr j)).target
  let O₀:Set SpaceModel:=(C.chart (.inr j)) '' R.physicalRoom (.cap j)
  let U:Set SpaceTimeModel:=(fun w=>PS (F w)) ⁻¹' O₀ ∩ (axisRead 1)⁻¹' Ioo (-r₀) r₀
  have xC:x∈(C.chart (.inr j)).source:=R.physicalRoom_home (.cap j) pure
  have Ot:IsOpen O:=(C.chart (.inr j)).open_target.preimage PS.continuous
  have O₀t:IsOpen O₀:=(C.chart (.inr j)).isOpen_image_of_subset_source (R.physicalRoom_open (.cap j)) (fun _ h=>h.1)
  have Ut:IsOpen U:=(O₀t.preimage (PS.continuous.comp F.continuous)).inter
    (isOpen_Ioo.preimage (axisRead 1).continuous)
  have Fz:F z=actualAxisRepack.symm (0,y):=F.apply_symm_apply _
  have zu:z∈U:=by
    refine ⟨?_,zz⟩
    change PS (F z)∈O₀
    rw [Fz]
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2∈O₀
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨x,pure,rfl⟩
  let A0:=W.actualWholePhysicalFill old terminal
  let fixed:E→ℝ×SpaceModel:=fun w=>(s,PS w)
  have mapF:MapsTo fixed O (band ×ˢ (C.chart (.inr j)).target):=
    fun _ hw=>⟨hs,hw⟩
  have fc:ContDiffOn ℝ ∞ fixed O:=(contDiff_const.prodMk PS.contDiff).contDiffOn
  have Jdiff (m n:Ix4):ContDiffOn ℝ ∞ (fun w=>G w m n) O:=
    (A0.glued_joint_within (.inr j) m n).comp fc mapF
  have sign(w:SpaceTimeModel)(wo:w∈O):(G w).transpose=G w ∧ (G w).det<0:=by
    have B:= A0.physical_sign_and_frame hs (i:=(.inr j)) wo
    exact ⟨B.2.1,B.1⟩
  have geo(w:SpaceTimeModel)(wu:w∈U):F w∈O ∧ w 1∈Ioo (-r₀) r₀ ∧ ∃ xv:ActualFillingDouble d,
      xv∈R.physicalRoom (.cap j) ∧ xv∈(C.chart (.inr j)).source ∧
        C.chart (.inr j) xv=(actualAxisRepack (F w)).2:=by
    obtain ⟨v,vp,ve⟩:=wu.1
    have vx:v∈(C.chart (.inr j)).source:=vp.1
    refine ⟨?_,wu.2,v,vp,vx,ve⟩
    change PS (F w)∈(C.chart (.inr j)).target
    change C.chart (.inr j) v=PS (F w) at ve
    exact ve ▸ (C.chart (.inr j)).map_source vx
  have Aang:∀w∈U,c30rTod5DegenerateNativeAngle w∈Prod.snd '' (A.terminal j).target:=by
    intro w wu
    obtain ⟨Wo,_,v,vp,vs,vr⟩:=geo w wu
    have t: L.symm ((actualAxisRepack (F w)).2)∈(A.writtenDoubleChart (.inr j)).target:=
      (A.closedWrittenDoubleCover.repackNativeChart_target L (.inr j) _).mp Wo
    change actualFillingAbsCollarCoord (L.symm ((actualAxisRepack (F w)).2))∈(A.terminal j).target at t
    refine ⟨_,t,?_⟩
    have fcol:actualAxisRepack (F w)=(w 0,L (l*w 1,(w 2,w 3))):=
      (c30rTod5_the_old_pure_cap_exact_radius_rechart_has_the_identical_four_physical_columns
        L l (P.gapUnitsPos (R.label j)).ne' w w).1
    change (L.symm ((actualAxisRepack (F w)).2)).2=_
    rw [fcol,L.symm_apply_apply]
    rfl
  have small:∀w∈U,F w∈O ∧ w 1∈Ioo (-r₀) r₀ ∧ ∃v:ActualFillingDouble d,
      v∈R.physicalRoom (.cap j) ∧ C.chart (.inr j) v=(actualAxisRepack (F w)).2:=by
    intro w hw
    obtain ⟨a,b,v,hv,_,vr⟩:=geo w hw
    exact ⟨a,b,v,hv,vr⟩
  have Qp:=c30rTod6_the_same_installed_finite_cap_at_each_actual_positive_sharp_parameter_keeps_both_chosen_power_barrier_curvature_signs_and_positive_pressures_in_its_native_terminal_chart
    N Q band P W old terminal j s hs same kind clock r₀ h q hC U O Ut Ot z zu
    small Jdiff sign rad (fun w wu=>ang _ (Aang w wu))
  rw [Fz] at Qp
  exact Qp


/-- The original native solve and the corotating cap now have the same signed barrier at the same physical event. The actual physical filling opens its own curvature room. No zero or metric at another parameter is used. -/
theorem c30rTod6_at_each_true_parameter_both_nondegenerate_power_barriers_are_strict_in_the_actual_native_solver_chart_of_the_same_filled_cap_event
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (band:Set ℝ)(P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (old:Bool×C30RBase H)(terminal j:T)(s:ℝ)(hs:s∈band)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (kind:P.kind (R.label j)=.nondegenerate)(clock:P.timeUnits (R.label j)=1)
    (r₀:ℝ)(h q:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-r₀) r₀))
    (x:ActualFillingDouble d)(pure:x∈R.physicalRoom (.cap j))
    (i:C30RTod5SignedFillIndex H T)
    (xs:x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source)
    (U:ActualFillingDouble d→ℝ):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let k:C30RTod5SignedFillIndex H T:=.inr j
    let l:=P.gapUnits (R.label j)
    let ν:SpaceModel→ℝ:=fun y=>(L.symm y).1/l
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) r
    let Γ:=fun θ:Ang=>P.Γ j (s,θ)
    let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ang=>P.γ j (s,θ))
    let Y:=fun θ:Ang=>P.Y j (s,θ)
    (∀y∈(C.chart k).target,ν y∈Ioo (-r₀) r₀ ∧ U ((C.chart k).symm y)=h (ν y))→
    (∀ r∈Ioo (-r₀) r₀,0<S r ∧
      0<1-(P.κ (R.label j)*S r)^2*(deriv h r)^2 ∧
        (P.κ (R.label j)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (R.label j)*S r)^2*(deriv h r)^2)=q r ∧ deriv q r<0)→
    (∀θ∈Prod.snd '' (A.terminal j).target,
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ Y θ ∧ fderiv ℝ Γ θ (Y θ)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) θ=0)→
    let y:=C.chart i x
    let z:=actualAxisRepack.symm (0,y)
    let G:Cov2:=fun w=>(W.actualWholePhysicalFill old terminal).actualTensor s i (actualAxisRepack w).2
    let p (a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun x:ActualFillingDouble d=>a*U x)∘(C.chart i).symm)
    (∃O:Set SpaceModel,IsOpen O ∧ y∈O ∧ ContDiffOn ℝ 2 (U∘(C.chart i).symm) O) ∧
    0<stationaryGraphPressure G (p 1) z ∧ 0<stationaryGraphPressure G (p (-1)) z ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p 1)) z<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p (-1))) z:=by
  intro C k l ν S Γ γ Y read rad ang y z G p
  let F:=c30rTod5OldPureCapExactRadiusRechart L l (P.gapUnitsPos (R.label j)).ne'
  let z₀:=F.symm (actualAxisRepack.symm (0,C.chart k x))
  let y₀:=C.chart k x
  have fs:F z₀=actualAxisRepack.symm (0,y₀):=F.apply_symm_apply _
  have eq:l*z₀ 1=(L.symm y₀).1:=by
    have ff:= (c30rTod5_the_old_pure_cap_exact_radius_rechart_has_the_identical_four_physical_columns
      L l (P.gapUnitsPos (R.label j)).ne' z₀ z₀).1
    change actualAxisRepack (F z₀)=(z₀ 0,L (l*z₀ 1,(z₀ 2,z₀ 3))) at ff
    rw [fs,ContinuousLinearEquiv.apply_symm_apply] at ff
    have cmp:=congrArg (fun u:ℝ×SpaceModel=>(L.symm u.2).1) ff
    change (L.symm y₀).1=(L.symm (L (l*z₀ 1,(z₀ 2,z₀ 3)))).1 at cmp
    rw [L.symm_apply_apply] at cmp
    exact cmp.symm
  have rEq:z₀ 1=ν y₀:=by
    change z₀ 1=(L.symm y₀).1/l
    rw [←eq,mul_div_cancel_left₀ _ (P.gapUnitsPos (R.label j)).ne']
  have xk:x∈(C.chart k).source:=pure.1
  have r₀z:z₀ 1∈Ioo (-r₀) r₀:=rEq.symm ▸ (read y₀ ((C.chart k).map_source xk)).1
  have geom:=ownOpenPowerComparisonFromTheSameActualBand6
    N Q band P W old terminal j s hs same kind clock r₀ h q hC x pure r₀z rad ang
  let O:=C.trueTransitionDomain i k
  let f:=C.trueTransition i k
  have Oo:IsOpen O:=C.true_transition_domain_open i k
  have Oy:y∈O:=(C.true_transition_reads_the_same_point i k x xs xk).1
  have nu:ContDiff ℝ ∞ ν:=(contDiff_fst.comp L.symm.contDiff).div_const _
  have hk:ContDiffOn ℝ ∞ (U∘(C.chart k).symm) (C.chart k).target:=
    (hC.comp nu.contDiffOn (fun y hy=>(read y hy).1)).congr (fun y hy=>(read y hy).2)
  have fi:MapsTo f O ((C.chart k).target):=fun w hw=>
    (C.chart k).map_source hw.2
  have ui:ContDiffOn ℝ ∞ (U∘(C.chart i).symm) O:=by
    refine (hk.comp (C.true_transition_smooth i k) fi).congr ?_
    intro w hw
    change U ((C.chart i).symm w)=U ((C.chart k).symm ((C.chart k) ((C.chart i).symm w)))
    rw [(C.chart k).left_inv (show (C.chart i).symm w∈(C.chart k).source from hw.2)]
  let W₀:=W.actualWholePhysicalFill old terminal
  let wk:=actualAxisRepack.symm (0,y₀)
  let Gk:Cov2:=fun w=>W₀.actualTensor s k (actualAxisRepack w).2
  let Uₖ (a:ℝ):SpaceModel→ℝ:=(fun x:ActualFillingDouble d=>a*U x)∘(C.chart k).symm
  let Pk (a:ℝ):GraphSlopeField:=c30rHeightSlope (Uₖ a)
  let Qk (a:ℝ):GraphSlopeField:=c30rHeightSlope (fun y=>a*h (ν y))
  have sameSlope(a:ℝ):Pk a=ᶠ[𝓝 wk] Qk a:=by
    have R:(actualAxisRepack wk).2=y₀:=congrArg Prod.snd (actualAxisRepack.apply_symm_apply (0,y₀))
    have Wp:∀ᶠ w in 𝓝 wk,(actualAxisRepack w).2∈(C.chart k).target:=
      (continuous_snd.comp actualAxisRepack.continuous).continuousAt.eventually
        (by change ∀ᶠ v in 𝓝 ((actualAxisRepack wk).2),v∈(C.chart k).target
            rw [R];exact (C.chart k).open_target.eventually_mem ((C.chart k).map_source xk))
    filter_upwards [Wp] with w wp
    have fn:Uₖ a=ᶠ[𝓝 (actualAxisRepack w).2]fun y=>a*h (ν y):=
      ((C.chart k).open_target.eventually_mem wp).mono (fun y hy=>congrArg (fun v:ℝ=>a*v) (read y hy).2)
    funext i
    unfold Pk Qk c30rHeightSlope
    rw [fn.fderiv_eq]
  have pEq(a:ℝ):stationaryGraphPressure Gk (Pk a) wk=stationaryGraphPressure Gk (Qk a) wk:=by
    have q:Pk a wk=Qk a wk:=(sameSlope a).eq_of_nhds
    simp only [stationaryGraphPressure,q]
  have curvEq(a:ℝ):chartVectorDivergence Gk (stationaryGraphNormalCoord Gk (Pk a)) wk=
      chartVectorDivergence Gk (stationaryGraphNormalCoord Gk (Qk a)) wk:=by
    have e:stationaryGraphNormalCoord Gk (Pk a)=ᶠ[𝓝 wk] stationaryGraphNormalCoord Gk (Qk a):=
      (sameSlope a).mono (fun w e=>by simp only [stationaryGraphNormalCoord,stationaryGraphPressure,e])
    unfold chartVectorDivergence
    congr 1
    funext i
    have d:(fun w=>stationaryGraphNormalCoord Gk (Pk a) w i)=ᶠ[𝓝 wk]
        (fun w=>stationaryGraphNormalCoord Gk (Qk a) w i):=
      e.mono (fun w h=>congrArg (fun v:SpaceTimeModel=>v i) h)
    unfold chartPartial
    rw [d.fderiv_eq,e.eq_of_nhds]
  change 0<stationaryGraphPressure Gk (Qk 1) wk ∧
    0<stationaryGraphPressure Gk (Qk (-1)) wk ∧
    chartVectorDivergence Gk (stationaryGraphNormalCoord Gk (Qk 1)) wk<0 ∧
    0<chartVectorDivergence Gk (stationaryGraphNormalCoord Gk (Qk (-1))) wk at geom
  have trans(a:ℝ)(pri:0<stationaryGraphPressure Gk (Pk a) wk):
      0<stationaryGraphPressure G (p a) z ∧
      chartVectorDivergence Gk (stationaryGraphNormalCoord Gk (Pk a)) wk=
        chartVectorDivergence G (stationaryGraphNormalCoord G (p a)) z:=by
    exact c30rTod5_the_same_barrier_height_in_another_true_installed_chart_gives_the_actual_solver_all_of_its_pressure_and_curvature
      C _ W₀ s hs k i x xk xs (fun u=>a*U u) _ O (C.chart k).open_target Oo
      ((C.chart k).map_source xk) Oy ((contDiffOn_const.mul hk).of_le (by simp))
      ((contDiffOn_const.mul ui).of_le (by simp)) pri
  have upper:=trans 1 ((pEq 1).symm ▸ geom.1)
  have lower:=trans (-1) ((pEq (-1)).symm ▸ geom.2.1)
  refine ⟨⟨O,Oo,Oy,ui.of_le (by simp)⟩,upper.1,lower.1,?_,?_⟩
  · rw [←upper.2,curvEq];exact geom.2.2.1
  · rw [←lower.2,curvEq];exact geom.2.2.2


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_at_each_true_parameter_both_nondegenerate_power_barriers_are_strict_in_the_actual_native_solver_chart_of_the_same_filled_cap_event
