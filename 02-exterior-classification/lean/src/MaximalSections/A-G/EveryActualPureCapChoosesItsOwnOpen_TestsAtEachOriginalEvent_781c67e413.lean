import C30RTod5TheSameActualPureCapPaysItsTwoStrictPowerCurvaturesAndPressuresInItsCurrentOriginalParameterRoom
import C30RTod5TheSamePhysicalDoublePaysItsEntireFourDimensionalNativeCocycleAtEveryActualTimeAndOriginalSpatialOverlapR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
local notation "Ang"=>ℝ×ℝ

variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ang}
 {L:(ℝ×Ang)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}


set_option maxHeartbeats 0 in
theorem c30rTod5_the_same_actual_pure_end_supplies_its_open_current_physical_tensor_room_at_each_parameter_before_strict_comparison
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {band:Set ℝ} (P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (s:ℝ)(hs:s∈band)
    (old:Bool×C30RBase H)(terminal:T)(j:T)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (inner:P.kind (R.label j)≠.asymptoticallyFlat)(clock:P.timeUnits (R.label j)=1)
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
    let V:=fun θ:Ang=>P.W j (s,θ)
    let y:=C.chart (.inr j) x
    let z:=F.symm (actualAxisRepack.symm (0,y))
    (z 1∈Ioo (-r₀) r₀)→
    (∀ r∈Ioo (-r₀) r₀,0<S r ∧
      (if P.kind (R.label j)=.nondegenerate then
        0<1-(P.κ (R.label j)*S r)^2*(deriv h r)^2 ∧
        (P.κ (R.label j)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (R.label j)*S r)^2*(deriv h r)^2)=q r
      else 0<1-(S r)^4*(deriv h r)^2 ∧
        (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=q r) ∧ deriv q r<0)→
    (∀θ∈Prod.snd '' (A.terminal j).target,
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ V θ ∧ DifferentiableAt ℝ Y θ ∧
      fderiv ℝ Γ θ (V θ)=0 ∧ fderiv ℝ Γ θ (Y θ)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • V y) θ=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) θ=0)→
    let f (σ:ℝ) (y:SpaceModel):ℝ:=σ*h ((L.symm y).1/l)
    let p (σ:ℝ):GraphSlopeField:=c30rHeightSlope (f σ)
    0<stationaryGraphPressure G (p 1) (actualAxisRepack.symm (0,y)) ∧
    0<stationaryGraphPressure G (p (-1)) (actualAxisRepack.symm (0,y)) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p 1)) (actualAxisRepack.symm (0,y))<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p (-1))) (actualAxisRepack.symm (0,y)):=by
  classical
  intro C l F G S Γ γ Y V y z zz rad ang f p
  let PS:SpaceTimeModel→L[ℝ]SpaceModel:=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let O:Set SpaceTimeModel:=PS ⁻¹' (C.chart (.inr j)).target
  let O₀:Set SpaceModel:=(C.chart (.inr j)) '' R.physicalRoom (.cap j)
  let U:Set SpaceTimeModel:=(fun w=>PS (F w)) ⁻¹' O₀ ∩ (axisRead 1)⁻¹' Ioo (-r₀) r₀
  have xC:x∈(C.chart (.inr j)).source:=pure.1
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
  have Jdiff (m n:Ix4):ContDiffOn ℝ ∞ (fun w=>G w m n) O:=
    (A0.glued_joint_within (.inr j) m n).comp
      (contDiff_const.prodMk PS.contDiff).contDiffOn
      (fun _ q=>⟨hs,q⟩)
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
  have Qp:=c30rTod5_the_very_same_installed_pure_inner_cap_has_its_current_two_power_curvatures_and_strict_pressures_for_each_genuine_parameter
    N Q P W s hs old terminal j same inner clock r₀ h q hC U O Ut Ot z zu geo Jdiff sign rad
      (fun w wu=>ang _ (Aang w wu))
  rw [Fz] at Qp
  exact Qp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_pure_end_supplies_its_open_current_physical_tensor_room_at_each_parameter_before_strict_comparison
