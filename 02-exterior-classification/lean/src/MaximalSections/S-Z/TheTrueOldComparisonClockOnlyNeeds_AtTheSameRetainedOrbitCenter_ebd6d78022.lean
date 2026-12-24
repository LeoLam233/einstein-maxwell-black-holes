import C30RTod5TheSameTemporalComparisonPressureOpensOneWholePhysicalBufferAtAllNearbyClosedParametersR2
import C30RTod5TheSameRetainedReferenceClockKeepsItsFutureSignOnTheActualSharpParameterBandR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

theorem c30rTod5_fixed_true_rim_clock_evaluates_the_same_physical_affine_column_for_every_written_time
    (w : SpaceModel→ℝ) (c h a : ℝ) (y v : SpaceModel)
    (H : DifferentiableAt ℝ w y) :
    fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,y))
      (actualAxisRepack.symm (a,v))=a-fderiv ℝ w y v := by
  let π : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let z := actualAxisRepack.symm (h,y)
  let W := actualAxisRepack.symm (a,v)
  have zy : π z=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have Wv : π W=v := by
    change (actualAxisRepack (actualAxisRepack.symm (a,v))).2=v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have Wa : axisRead 0 W=a := by
    change (actualAxisRepack (actualAxisRepack.symm (a,v))).1=a
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have d : DifferentiableAt ℝ w (π z) := zy.symm ▸ H
  have D : HasFDerivAt (c30rTod5TrueComparisonClock w c)
      (axisRead 0-(fderiv ℝ w (π z)).comp π) z :=
    ((axisRead 0).hasFDerivAt.sub (d.hasFDerivAt.comp z π.hasFDerivAt)).add_const c
  change fderiv ℝ (c30rTod5TrueComparisonClock w c) z W=_
  rw [D.fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,zy,Wa,Wv]


/-- Only the actual centered original site needs testing. The
comparison-clock pressure and the sign of its evaluation on the
same transported affine future field pass to every existing
solver chart at every value of the affine time. -/
theorem c30rTod5_a_true_comparison_clock_keeps_its_positive_pressure_and_future_sign_in_every_old_native_solver_chart_if_paid_at_its_same_center
    {B:Type*}[TopologicalSpace B][T2Space B][ChartedSpace SpaceModel B]
    [IsManifold CutModel ∞ B][PreconnectedSpace B]
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (s c:ℝ)(C:C30RTod5PhysicalFutureAffineColumn A F s)(w:B→ℝ)
    (W:∀p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (V:Set B)
    (atSite:∀x∈V,
      let y:=A.chart x x
      let z:=actualFillingNativeADMRead x y
      let G:=(F.nativeSharp s).metricAt 0 x
      let θ:=c30rTod5TrueComparisonClock (w∘(A.chart x).symm) c
      0<graphActualClockSquare G θ z ∧
      0<fderiv ℝ θ z (actualAxisRepack.symm (1,C.v x y))):
    ∀p z,(actualAxisRepack z).2∈(A.chart p).target→
      (A.chart p).symm (actualAxisRepack z).2∈V→
      let G:=(F.nativeSharp s).metricAt 0 p
      let θ:=c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
      0<graphActualClockSquare G θ z ∧
      0<fderiv ℝ θ z (actualAxisRepack.symm (1,C.v p (actualAxisRepack z).2)):=by
  intro p z Y Vx G θ
  let y:=(actualAxisRepack z).2
  let h:=(actualAxisRepack z).1
  let q:=(A.chart p).symm y
  let y₀:=A.chart q q
  let z₀:=actualFillingNativeADMRead q y₀
  have qS:q∈(A.chart p).source:=(A.chart p).map_target Y
  have xy:A.chart p q=y:=(A.chart p).right_inv Y
  have Y₀:y₀∈(A.chart q).target:=(A.chart q).map_source (A.memSource q)
  have O:q∈(A.chart p).source∩(A.chart q).source:=⟨qS,A.memSource q⟩
  have same:z=actualAxisRepack.symm (h,y):=(actualAxisRepack.symm_apply_apply z).symm
  have test:=atSite q Vx
  let W₂ (p:B):= (W p).of_le (show (2:ℕ∞ω)≤∞ by simp)
  have left:=c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp s) 0 w W₂ p y Y c h
  have right:=c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp s) 0 w W₂ q y₀ Y₀ c 0
  have eq:(A.chart q).symm y₀=q:=(A.chart q).left_inv (A.memSource q)
  have press:0<graphActualClockSquare G θ z:=by
    have up := test.1
    change 0<graphActualClockSquare ((F.nativeSharp s).metricAt 0 q)
      (c30rTod5TrueComparisonClock (w∘(A.chart q).symm) c) (actualAxisRepack.symm (0,y₀)) at up
    change graphActualClockSquare ((F.nativeSharp s).metricAt 0 q)
      (c30rTod5TrueComparisonClock (w∘(A.chart q).symm) c) (actualAxisRepack.symm (0,y₀))=
      actualFillingCenteredNativePressure A (F.nativeSharp s) 0 ((A.chart q).symm y₀)
        (w∘(A.chart ((A.chart q).symm y₀)).symm) at right
    rw [right,eq] at up
    rw [same,left]
    exact up
  have qt : A.transition p q y = y₀ := by
    change (A.chart q) ((A.chart p).symm y)=y₀
    rfl
  let V₀ := (A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source
  have VO:IsOpen V₀:=(A.chart p).continuousOn_symm.isOpen_inter_preimage (A.chart p).open_target (A.chart q).open_source
  have yV:y∈V₀:=⟨Y,A.memSource q⟩
  have wEq:(w∘(A.chart p).symm)=ᶠ[𝓝 y](w∘(A.chart q).symm)∘A.transition p q:=by
    filter_upwards [VO.eventually_mem yV] with a aV
    change w ((A.chart p).symm a)=w ((A.chart q).symm ((A.chart q) ((A.chart p).symm a)))
    rw [(A.chart q).left_inv aV.2]
  have Dp:=((W p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have Dq:=((W q).contDiffAt ((A.chart q).open_target.mem_nhds Y₀)).differentiableAt (by simp)
  have J:DifferentiableAt ℝ (A.transition p q) y:=by
    rw [←xy]
    exact (F.transition p q q O).differentiableAt (by simp)
  have DD:DifferentiableAt ℝ (w∘(A.chart q).symm) (A.transition p q y):=qt.symm ▸ Dq
  have row:=((DD.hasFDerivAt.comp y J.hasFDerivAt).fderiv)
  rw [qt] at row
  have col:=DFunLike.congr_fun (wEq.fderiv_eq.trans row) (C.v p y)
  change fderiv ℝ (w∘(A.chart p).symm) y (C.v p y)=
    fderiv ℝ (w∘(A.chart q).symm) y₀ (fderiv ℝ (A.transition p q) y (C.v p y)) at col
  have read:=C.actualChange p q q O
  rw [xy] at read
  rw [read] at col
  refine ⟨press,?_⟩
  have test' := (atSite q Vx).2
  change 0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart q).symm) c)
    (actualAxisRepack.symm (0,y₀)) (actualAxisRepack.symm (1,C.v q y₀)) at test'
  rw [c30rTod5_fixed_true_rim_clock_evaluates_the_same_physical_affine_column_for_every_written_time
    (w∘(A.chart q).symm) c 0 1 y₀ (C.v q y₀) Dq] at test'
  change 0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) z
    (actualAxisRepack.symm (1,C.v p y))
  rw [same,c30rTod5_fixed_true_rim_clock_evaluates_the_same_physical_affine_column_for_every_written_time
    (w∘(A.chart p).symm) c h 1 y (C.v p y) Dp,col]
  exact test'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_comparison_clock_keeps_its_positive_pressure_and_future_sign_in_every_old_native_solver_chart_if_paid_at_its_same_center
