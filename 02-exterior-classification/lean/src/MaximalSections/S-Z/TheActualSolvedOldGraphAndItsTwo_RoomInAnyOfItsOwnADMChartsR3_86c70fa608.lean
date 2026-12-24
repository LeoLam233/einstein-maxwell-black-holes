import C30RTod5EachActualStationaryGraphAndBarrierProducesItsLocalComparisonJetsFromOnePhysicalMetricChartR6
import C30RTod5TheGenuineSpacelikePressureOfEachOriginalStationaryBarrierPaysItsOwnStrictContactSymbolWithoutAnyExtraCoframeR2
import TOD4_GRAPH_ACTUAL_VERTICAL_SPACETIME_DIV_READ_R2
import C30RLead14ActualSmoothFillingOpens
import NULL_AREA_CHART_GRADIENT_JET_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X]

set_option maxHeartbeats 0 in
/-- The already solved original nonlinear equation supplies the
actual zero curvature in the very chart of the two physical power
barriers. Their positive pressure gives their true Hessian symbol
automatically. This is local and works through the real artificial
join, not only on uncut charts. -/
theorem c30rTod5_the_actual_solved_old_graph_requires_only_the_two_original_open_barrier_germs_and_comparison_signs
    (A:ActualSpatialMetricAtlas X)(D:ActualFillingNativeADMAtlas A)
    (s:ℝ)(u lo hi:X→ℝ)
    (U:∀p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P:D.pressureAdmissible s u)(Z:actualFillingCompactADMPhysicalResidual A D s u=0)
    (p x:X)(src:x∈(A.chart p).source)
    (lc:∃O:Set SpaceModel,IsOpen O ∧ (A.chart p) x∈O ∧ ContDiffOn ℝ 2 (lo∘(A.chart p).symm) O)
    (hc:∃O:Set SpaceModel,IsOpen O ∧ (A.chart p) x∈O ∧ ContDiffOn ℝ 2 (hi∘(A.chart p).symm) O):
    let q:=(A.chart p) x
    let read:=actualFillingNativeADMRead p
    let G:=D.metricAt s p
    let PS:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    let sl(v:X→ℝ):GraphSlopeField:=fun y i=>fderiv ℝ (v∘(A.chart p).symm) (PS y) (endUnitAxis i)
    (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀b c,actualFillingPair4 (G (read q)) b c=graphMinkowskiPair (L b) (L c))→
    0<stationaryGraphPressure G (sl lo) (read q)→0<stationaryGraphPressure G (sl hi) (read q)→
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (sl lo)) (read q)→
    chartVectorDivergence G (stationaryGraphNormalCoord G (sl hi)) (read q)<0→
    Nonempty (C30RTod5OnePhysicalTwoBarrierRoom u lo hi x):=by
  intro q read G PS sl Lor presL presH plus minus
  obtain ⟨L,LR⟩:=Lor
  let O:=(A.chart p).target
  have Op:IsOpen O:=(A.chart p).open_target
  have Q:q∈O:=(A.chart p).map_source src
  let Book:=D.registerSameHeight s u U P
  obtain ⟨N,IS⟩:=actualFilling_native_ADM_metric_same_negative_and_symmetric D s p q Q
  change (G (read q)).det<0 at N
  change ((G (read q))⁻¹).transpose=(G (read q))⁻¹ at IS
  have GS:(G (read q)).transpose=G (read q):=by
    change (D.metricAt s p (actualFillingNativeADMRead p q)).transpose=D.metricAt s p (actualFillingNativeADMRead p q)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p q Q,Matrix.mul_assoc]
  have Pr(y:SpaceModel):PS (read y)=y:=by
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have Pt:PS (eAxis 0)=0:=by
    change (actualAxisRepack (eAxis 0)).2=0
    rw [actual_axisRepack_axis0]
  have MJ:MetricJetAt G (read q):=by
    intro i j
    let f:=fun y=>G (read y) i j
    have F:ContDiffOn ℝ ∞ f O:=Book.metricSmooth p i j
    have fd:DifferentiableAt ℝ f q:=((F q Q).contDiffAt (Op.mem_nhds Q)).differentiableAt (by simp)
    have fx:DifferentiableAt ℝ f (PS (read q)):=by rw [Pr];exact fd
    have C:(fun z=>G z i j)=f∘PS:=by
      funext z
      change (actualFillingADMShiftMatrix (D.metric p (PS z)) (D.shift p (PS z)) s) i j=
        (actualFillingADMShiftMatrix (D.metric p (PS (read (PS z)))) (D.shift p (PS (read (PS z)))) s) i j
      rw [Pr]
    rw [C]
    exact fx.comp (read q) PS.differentiableAt
  let J:SpaceModel→L[ℝ]SpaceTimeModel:=
    actualAxisRepack.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)
  have rJ:HasFDerivAt read J q:=
    actualAxisRepack.symm.hasFDerivAt.comp q (ContinuousLinearMap.inr ℝ ℝ SpaceModel).hasFDerivAt
  have axes(i:Ix3):J (endUnitAxis i)=eAxis i.succ:=by
    change actualAxisRepack.symm (0,endUnitAxis i)=_
    rw [←actualGraph_axisRepack_all_horizontal_axes i,ContinuousLinearEquiv.symm_apply_apply]
  let A₀:C30RTod5NativeStationaryComparisonRead G read q:=
    ⟨J,rJ,axes,MJ,nullArea_chartMetric_inverse_differentiableAt G MJ N.ne,GS,N⟩
  have steady:∀ᶠ h in 𝓝 (0:ℝ),G (normChartLine (read q) (eAxis 0) h)=G (read q):=
    Filter.Eventually.of_forall (fun h=>by
      have eq:PS (normChartLine (read q) (eAxis 0) h)=PS (read q):=by simp [normChartLine,Pt]
      change actualFillingADMShiftMatrix (D.metric p (PS (normChartLine (read q) (eAxis 0) h)))
        (D.shift p (PS (normChartLine (read q) (eAxis 0) h))) s=_
      rw [eq]
      rfl)
  have sl_eq(v:X→ℝ)(j:Ix3):sl v (read q) j=fderiv ℝ (v∘(A.chart p).symm) q (endUnitAxis j):=by
    dsimp only [sl]
    rw [Pr]
  have sl_old:sl u=actualFillingNativeGraphSlope A u p:=rfl
  have mk(v:X→ℝ)(O':Set SpaceModel)(O'o:IsOpen O')(Q':q∈O')
      (C:ContDiffOn ℝ 2 (v∘(A.chart p).symm) O')(P':0<stationaryGraphPressure G (sl v) (read q)):
      ∃J:C30RTod5PhysicalBarrierHeightJets G read q (v∘(A.chart p).symm),J.actual.p=sl v:=by
    have P₀:0<stationaryGraphPressure G (fun _ j=>fderiv ℝ (v∘(A.chart p).symm) q (endUnitAxis j)) (read q):=by
      unfold stationaryGraphPressure at P' ⊢
      simpa only [sl_eq] using P'
    have E:=c30rTod5_the_actual_stationary_contact_symbol_is_strictly_positive_from_only_the_same_lorentz_metric_and_graph_pressure
      G (read q) (fderiv ℝ (v∘(A.chart p).symm) q) N GS P₀ L LR
    exact c30rTod5_every_smooth_spacelike_original_stationary_height_pays_its_own_physical_local_comparison_data
      G read q (v∘(A.chart p).symm) A₀ O' O'o Q' C PS (Filter.Eventually.of_forall Pr) Pt steady P₀ E
  obtain ⟨Au,Aue⟩:=mk u O Op Q (U p) (sl_old.symm ▸ P p q Q)
  obtain ⟨Oₗ,Oₗo,ql,lh⟩:=lc
  obtain ⟨Oₕ,Oₕo,qh,hh⟩:=hc
  obtain ⟨Al,Ale⟩:=mk lo Oₗ Oₗo ql lh presL
  obtain ⟨Ah,Ahe⟩:=mk hi Oₕ Oₕo qh hh presH
  have equal:Book.residual=actualFillingCompactADMPhysicalResidual A D s u:=by
    funext y
    rw [Book.residual_reads_actual_written y y (A.memSource y)]
    rfl
  have zero:Book.residual=0:=equal.trans Z
  let ρ:=actualHorizontalChartDensity (A.metric p)
  let ψ(i:Ix3)(y:SpaceModel):=stationaryGraphSpatialFlux G (sl u) (read y) i
  have pos(y:SpaceModel)(Y:y∈O):0<ρ y:=Real.sqrt_pos.2 (A.metricPositive p y Y)
  have S:=Book.residual_reads_actual_written p x src
  rw [congrFun zero x] at S
  change 0=actualSpatialCoordinateDivergence
    (actualNativeSpatialVolumeCurrent (A.metric p)
      (actualFillingRegisteredGraphCurrent A Book.G Book.read Book.slope p)) q/ρ q at S
  have W:actualSpatialCoordinateDivergence
    (actualNativeSpatialVolumeCurrent (A.metric p)
      (actualFillingRegisteredGraphCurrent A Book.G Book.read Book.slope p)) q=0:=
    (div_eq_zero_iff.mp S.symm).resolve_right (pos q Q).ne'
  have raw(i:Ix3):(fun y=>actualNativeSpatialVolumeCurrent (A.metric p)
      (actualFillingRegisteredGraphCurrent A Book.G Book.read Book.slope p) y i)=ᶠ[𝓝 q] ψ i:=by
    filter_upwards [Op.eventually_mem Q] with y Y
    change ρ y*(ψ i y/ρ y)=ψ i y
    field_simp [(pos y Y).ne']
  let v:=u∘(A.chart p).symm
  let f:=fun y=>c30rTod5StationaryFluxOfReadSlope G read (y,fderiv ℝ v y)
  have refl(i:Ix3):(fun y=>f y i)=ψ i:=by
    funext y
    change stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ v y (endUnitAxis j)) (read y) i=ψ i y
    unfold ψ stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
    simp only [v,sl,Pr]
  have fd:DifferentiableAt ℝ f q:=by
    let k:=fun y:SpaceModel=>(y,fderiv ℝ v y)
    have dk:DifferentiableAt ℝ k q:=differentiableAt_id.prodMk Au.second.differentiableAt
    change DifferentiableAt ℝ (c30rTod5StationaryFluxOfReadSlope G read∘k) q
    have d:DifferentiableAt ℝ (c30rTod5StationaryFluxOfReadSlope G read) (k q):=Au.flux.differentiableAt
    exact d.comp q dk
  have deriv(i:Ix3):fderiv ℝ f q (endUnitAxis i) i=fderiv ℝ (ψ i) q (endUnitAxis i):=by
    let ev:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
    have e:HasFDerivAt (ψ i) (ev.comp (fderiv ℝ f q)) q:=
      (ev.hasFDerivAt.comp q fd.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun y=> (congrFun (refl i) y).symm))
    rw [e.fderiv]
    rfl
  have F:c30rTod5StationaryGraphDivergenceInItsOwnRead G read v q=0:=by
    unfold c30rTod5StationaryGraphDivergenceInItsOwnRead
    rw [←W]
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ f q (endUnitAxis i) i=
      fderiv ℝ (fun y=>actualNativeSpatialVolumeCurrent (A.metric p)
        (actualFillingRegisteredGraphCurrent A Book.G Book.read Book.slope p) y i) q (endUnitAxis i)
    rw [deriv, (raw i).fderiv_eq]
  have old:=c30rTod5_the_actual_weighted_stationary_comparison_divergence_is_the_true_four_dimensional_mean_times_its_own_volume
    G read q v A₀ Au.actual
  have volume:chartVolumeDensity G (read q)≠0:=Real.sqrt_ne_zero'.mpr (abs_pos.mpr N.ne)
  have old₀:chartVectorDivergence G (stationaryGraphNormalCoord G Au.actual.p) (read q)=0:=
    (mul_eq_zero.mp (old.symm.trans F)).resolve_right volume
  exact ⟨⟨A.chart p,src,G,read,A₀,IS,Au,Al,Ah,old₀,Ale.symm ▸ plus,Ahe.symm ▸ minus⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_solved_old_graph_requires_only_the_two_original_open_barrier_germs_and_comparison_signs
