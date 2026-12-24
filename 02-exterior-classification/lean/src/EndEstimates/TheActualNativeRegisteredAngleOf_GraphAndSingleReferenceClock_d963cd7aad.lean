import C30RSeatSpin.OriginalPhysicalOneFixedTrueOriginalClockExtendsAcrossEveryActualCofinalFillingWithTheSameNativeTensorAndDerivativeReserveR5
import C30RSeatSpin.OriginalPhysicalTheSameMaterialUnitNormalTransfersItsMeasuredAbsolutePriceToItsOwnCenteredNativeRimAngleR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- The boundary angle that a compact weighted maximum consumes is literally
the original physical moving normal against the one fixed original clock.
The comparison is at the actual solution height. The orbit embedding sends
one open original chart to this particular fill, and its outside values and
the padded reference's values away from the orbit never enter. -/
theorem c30rTod6_the_same_registered_comparison_angle_on_each_different_filling_is_the_literal_angle_of_its_moving_original_graph_against_one_true_reference_clock
    {X B:Type*}[TopologicalSpace X][TopologicalSpace B][T2Space B][CompactSpace B]
    [ChartedSpace SpaceModel B][IsManifold CutModel ∞ B]
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)(s:ℝ)
    (P:OpenPartialHomeomorph X B)(E:OpenPartialHomeomorph X SpaceModel)
    (V:Set X)(Vo:IsOpen V)(VP:V⊆P.source)(q:X)(qV:q∈V)(qE:q∈E.source)
    (k:B)(G:Cov2)(u b:B→ℝ)(w:X→ℝ)
    (uc:∀p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (bc:∀p,ContDiffOn ℝ 2 (b∘(A.chart p).symm) (A.chart p).target)
    (pos:(F.nativeSharp s).pressureAdmissible 0 u)
    (near:b=ᶠ[𝓝 (P q)] w∘P.symm)
    (same:∀x∈V,x∈E.source→P x∈(A.chart k).source ∧ A.chart k (P x)=E x ∧
       ∀t:ℝ,(F.nativeSharp s).metricAt 0 k (actualAxisRepack.symm (t,E x))=G (actualAxisRepack.symm (t,E x)))
    (c:ℝ):
    let z:=actualAxisRepack.symm (u (P q),E q)
    let h:=fun y=>u (P (E.symm y))
    let θ:=c30rTod5TrueComparisonClock (w∘E.symm) c
    ((F.nativeSharp s).registerSameHeight 0 u uc pos).writtenFixedComparisonAngle b (P q) (A.chart (P q) (P q))=
      -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z) (graphActualTemporalObserver G θ z):=by
  intro z h θ
  let J:=A.chart k
  let G':=(F.nativeSharp s).metricAt 0 k
  let h':=u∘J.symm
  let θ':=c30rTod5TrueComparisonClock (b∘J.symm) c
  have orig:=same q qV qE
  have yJ:J.symm (E q)=P q:=(congrArg J.symm orig.2.1.symm).trans (J.left_inv orig.1)
  have tJ:E q∈J.target:=orig.2.1 ▸ J.map_source orig.1
  have side:=E.continuousOn_symm.isOpen_inter_preimage E.open_target Vo
  have member:E q∈E.target∩E.symm ⁻¹' V:=⟨E.map_source qE,by simpa only [mem_preimage,E.left_inv qE] using qV⟩
  obtain ⟨W,wo,yw,_,_,wb,_⟩:=c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
    P E J V Vo VP q qV qE G G' w b c near same
  have eh:h'=ᶠ[𝓝 (E q)] h:=by
    filter_upwards [side.mem_nhds member] with y hy
    have r:=same (E.symm y) hy.2 (E.map_target hy.1)
    have e:J (P (E.symm y))=y:=r.2.1.trans (E.right_inv hy.1)
    exact congrArg u ((congrArg J.symm e.symm).trans (J.left_inv r.1))
  have spatial:(actualAxisRepack z).2=E q:=by
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  let O:Set SpaceTimeModel:=(fun x:SpaceTimeModel=>(actualAxisRepack x).2) ⁻¹' W
  have oo:IsOpen O:=wo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have zo:z∈O:=by change (actualAxisRepack z).2∈W; rw [spatial];exact yw
  have cl:θ'=ᶠ[𝓝 z] θ:=by
    filter_upwards [oo.mem_nhds zo] with x hx
    change axisRead 0 x-(b∘J.symm) (actualAxisRepack x).2+c=axisRead 0 x-(w∘E.symm) (actualAxisRepack x).2+c
    rw [wb hx]
  have mat:G' z=G z:=orig.2.2 (u (P q))
  have slopes:actualGraphVerticalPhysicalSlope h' z=actualGraphVerticalPhysicalSlope h z:=by
    funext i
    change (horizonWrittenDualVector (fderiv ℝ h' (actualAxisRepack z).2)) i=
      (horizonWrittenDualVector (fderiv ℝ h (actualAxisRepack z).2)) i
    rw [spatial,eh.fderiv_eq]
  have cov:graphActualClockCovector θ' z=graphActualClockCovector θ z:=by
    funext i
    change fderiv ℝ θ' z (eAxis i)=fderiv ℝ θ z (eAxis i)
    rw [cl.fderiv_eq]
  have norm:stationaryGraphNormalCoord G' (actualGraphVerticalPhysicalSlope h') z=
      stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z:=by
    simp only [stationaryGraphNormalCoord,stationaryGraphPressure,mat,slopes]
  have obs:graphActualTemporalObserver G' θ' z=graphActualTemporalObserver G θ z:=by
    simp only [graphActualTemporalObserver,graphActualClockSquare,graphActualClockGradient,mat,cov]
  have rd:=c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
       A F s u b uc bc pos k (E q) tJ (u (P q)) c
  change ((F.nativeSharp s).registerSameHeight 0 u uc pos).writtenFixedComparisonAngle b (J.symm (E q))
       (A.chart (J.symm (E q)) (J.symm (E q)))=
    -chartB G' z (stationaryGraphNormalCoord G' (actualGraphVerticalPhysicalSlope h') z) (graphActualTemporalObserver G' θ' z) at rd
  rw [yJ,norm,obs] at rd
  rw [rd]
  simp only [chartB_eval,mat]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_registered_comparison_angle_on_each_different_filling_is_the_literal_angle_of_its_moving_original_graph_against_one_true_reference_clock
