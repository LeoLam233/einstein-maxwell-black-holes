import C30RTod5TheSamePhysicalDoublePaysItsEntireFourDimensionalNativeCocycleAtEveryActualTimeAndOriginalSpatialOverlapR3
import C30RTod5TheGenuineInstalledPureCapKeepsItsExactChosenPowerCurvaturesAndBothPositivePressuresOnTheOriginalSignedTerminalChartR4

namespace EMClassification.Tod4
open Set Filter Topology Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {B I J:Type*}[TopologicalSpace B]{d:B→ℝ}

set_option maxHeartbeats 0 in
/-- The curvature of the very same physical graph barrier is independent
of which signed/terminal/original chart the actual compact solver chose. -/
theorem c30rTod5_the_same_barrier_height_in_another_true_installed_chart_gives_the_actual_solver_all_of_its_pressure_and_curvature
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(S:Set ℝ)
    (W:ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)(a:ℝ)(aS:a∈S)
    (i j:I)(x:ActualFillingDouble d)(xi:x∈(C.chart i).source)(xj:x∈(C.chart j).source)
    (h:ActualFillingDouble d→ℝ)
    (U₀ V₀:Set SpaceModel)(Uo₀:IsOpen U₀)(Vo₀:IsOpen V₀)
    (xi₀:C.chart i x∈U₀)(xj₀:C.chart j x∈V₀)
    (hi:ContDiffOn ℝ 2 (h∘(C.chart i).symm) U₀)
    (hj:ContDiffOn ℝ 2 (h∘(C.chart j).symm) V₀):
    let PS:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    let read(k:I):SpaceTimeModel:=actualAxisRepack.symm (0,C.chart k x)
    let G(k:I):Cov2:=fun z=>W.actualTensor a k (PS z)
    let p(k:I):GraphSlopeField:=fun z n=>fderiv ℝ (h∘(C.chart k).symm) (PS z) (endUnitAxis n)
    0<stationaryGraphPressure (G i) (p i) (read i)→
    0<stationaryGraphPressure (G j) (p j) (read j) ∧
    chartVectorDivergence (G i) (stationaryGraphNormalCoord (G i) (p i)) (read i)=
      chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (p j)) (read j):=by
  classical
  intro PS read G p hp
  let t(k:I):SpaceModel→ℝ:=h∘(C.chart k).symm
  let q:=read i
  let F:=c30rTod5ActualTimePreservingFourRechart (C.trueTransition i j)
  let θ(k:I):SpaceTimeModel→ℝ:=c30rTod5TrueComparisonClock (t k) 0
  let O(k:I):Set SpaceTimeModel:=PS⁻¹' (C.chart k).target
  have PSread(k:I):PS (read k)=C.chart k x:=by
    change (actualAxisRepack (actualAxisRepack.symm (0,C.chart k x))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have fx:=C.true_transition_reads_the_same_point i j x xi xj
  have qf:F q=read j:=by
    change actualAxisRepack.symm
      ((actualAxisRepack (actualAxisRepack.symm (0,C.chart i x))).1,
        C.trueTransition i j ((actualAxisRepack (actualAxisRepack.symm (0,C.chart i x))).2))=_
    simp only [ContinuousLinearEquiv.apply_symm_apply,fx.2,read]
  obtain ⟨U,Uo,Zu,FS,phys⟩:=
    c30rTod5_the_complete_stationary_transition_of_two_true_double_charts_preserves_the_same_full_physical_metric
      C S W a aS i j
  have qU:q∈U:=(Zu q).mpr (by
    change PS (read i)∈C.trueTransitionDomain i j
    rw [PSread]
    exact fx.1)
  have Oo(k:I):IsOpen (O k):=(C.chart k).open_target.preimage PS.continuous
  have oi:q∈O i:=by change PS (read i)∈(C.chart i).target;rw [PSread];exact (C.chart i).map_source xi
  have oj:F q∈O j:=by rw [qf];change PS (read j)∈(C.chart j).target;rw [PSread];exact (C.chart j).map_source xj
  have GS(k:I)(m n:Ix4):ContDiffOn ℝ ∞ (fun w=>G k w m n) (O k):=
    (W.glued_joint_within k m n).comp (contDiff_const.prodMk PS.contDiff).contDiffOn (fun _ h=>⟨aS,h⟩)
  have neg(k:I)(w:SpaceTimeModel)(wo:w∈O k):(G k w).det<0:=
    (W.physical_sign_and_frame aS (i:=k) wo).1
  have sym(k:I)(w:SpaceTimeModel)(wo:w∈O k):(G k w).transpose=G k w:=
    (W.physical_sign_and_frame aS (i:=k) wo).2.1
  have ofh(k:I)(w:SpaceTimeModel)(hs:ContDiffAt ℝ 2 (t k) (PS w)) (i:Ix3):
      DifferentiableAt ℝ (fun z=>p k z i) w:=by
    let E: (SpaceModel→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)
    change DifferentiableAt ℝ (E∘fderiv ℝ (t k)∘PS) w
    have dF:ContDiffAt ℝ 1 (fderiv ℝ (t k)) (PS w):=hs.fderiv_right (by norm_num [minSmoothness])
    exact (E.differentiableAt.comp _ (dF.differentiableAt (by norm_num))).comp _ PS.differentiableAt
  have xU:PS q∈U₀:=by rw [PSread];exact xi₀
  have yV:PS (F q)∈V₀:=by rw [qf,PSread];exact xj₀
  have ci:ContDiffAt ℝ 2 (t i) (PS q):=hi.contDiffAt (Uo₀.mem_nhds xU)
  have cj:ContDiffAt ℝ 2 (t j) (PS (F q)):=hj.contDiffAt (Vo₀.mem_nhds yV)
  have CInv(m n:Ix4):ContinuousAt (fun w=>(G i w)⁻¹ m n) q:=
    (actualMatrix_inverse_coefficient_contDiffOn (O i) (G i) (GS i)
         (fun w wo=>(neg i w wo).ne) m n).continuousOn.continuousAt ((Oo i).mem_nhds oi)
  have cb(m:Ix3):ContinuousAt (fun w=>p i w m) q:=(ofh i q ci m).continuousAt
  have sumC : ∀ (s:Finset Ix3)(f:Ix3→SpaceTimeModel→ℝ),
      (∀m∈s,ContinuousAt (f m) q)→ContinuousAt (fun w=>∑m∈s,f m w) q:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>intro f _;simpa only [Finset.sum_empty] using (continuousAt_const:ContinuousAt (fun _ : SpaceTimeModel=>(0:ℝ)) q)
    | @insert m s H IH=>
      intro f hh
      simp only [Finset.sum_insert H]
      exact (hh m (Finset.mem_insert_self _ _)).add (IH f (fun m h=>hh m (Finset.mem_insert_of_mem h)))
  have sum₁:ContinuousAt (fun w=>∑ m:Ix3,(G i w)⁻¹ 0 m.succ*p i w m) q:=
    sumC Finset.univ _ (fun m _=>(CInv 0 m.succ).mul (cb m))
  have sum₂:ContinuousAt (fun w=>∑ m:Ix3,∑ n:Ix3,(G i w)⁻¹ m.succ n.succ*p i w m*p i w n) q:=
    sumC Finset.univ _ (fun m _=>sumC Finset.univ _ (fun n _=>((CInv m.succ n.succ).mul (cb m)).mul (cb n)))
  have pC:ContinuousAt (stationaryGraphPressure (G i) (p i)) q:=
    (((continuousAt_const.sub (CInv 0 0)).add (continuousAt_const.mul sum₁)).sub sum₂)
  have pGood:∀ᶠ z in 𝓝 q,0<stationaryGraphPressure (G i) (p i) z:=pC.eventually (Ioi_mem_nhds hp)
  have eq:θ i=ᶠ[𝓝 q]fun z=>(1:ℝ)*θ j (F z)+0:=by
    filter_upwards [Uo.eventually_mem qU] with z zu
    have hU:PS z∈C.trueTransitionDomain i j:=(Zu z).mp zu
    have e:(C.chart i).symm (PS z)∈(C.chart j).source:=hU.2
    have tt:(F z) 0=z 0:=by
      change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,C.trueTransition i j (PS z)))).1=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have pp:PS (F z)=C.trueTransition i j (PS z):=by
      change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,C.trueTransition i j (PS z)))).2=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change z 0-t i (PS z)+0=1*((F z) 0-t j (PS (F z))+0)+0
    rw [tt,pp]
    simp only [t,Function.comp_apply,ActualPhysicalDoubleChartCover.trueTransition,(C.chart j).left_inv e,
      one_mul,add_zero]
  have pF:ContDiffAt ℝ 2 F q:=(FS.contDiffAt (Uo.mem_nhds qU)).of_le (by simp)
  have fC:ContinuousAt F q:=pF.continuousAt
  have sI:∀ᶠ z in 𝓝 q,DifferentiableAt ℝ (t i) (PS z):=by
    filter_upwards [show ∀ᶠ z in 𝓝 q,PS z∈U₀ from
      PS.continuous.continuousAt.preimage_mem_nhds (Uo₀.mem_nhds xU)] with z e
    exact (hi.contDiffAt (Uo₀.mem_nhds e)).differentiableAt (by norm_num)
  have sJ:∀ᶠ z in 𝓝 q,DifferentiableAt ℝ (t j) (PS (F z)):=by
    filter_upwards [show ∀ᶠ z in 𝓝 q,PS (F z)∈V₀ from
      (PS.continuous.continuousAt.comp fC).preimage_mem_nhds (Vo₀.mem_nhds yV)] with z e
    exact (hj.contDiffAt (Vo₀.mem_nhds e)).differentiableAt (by norm_num)
  have eqG:∀ᶠ z in 𝓝 q,
      z∈O i ∧ F z∈O j ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F z) ∧
      DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ (θ j) (F z) ∧ DifferentiableAt ℝ (θ i) z ∧
      (∀u v,chartB (G j) (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)=(1:ℝ)^2*chartB (G i) z u v) ∧
      graphActualClockCovector (θ j) (F z)=actualFillingTimeGraphConormal (p j (F z)) ∧
      graphActualClockCovector (θ i) z=actualFillingTimeGraphConormal (p i z) ∧
      0<stationaryGraphPressure (G i) (p i) z:=by
    filter_upwards [Uo.eventually_mem qU,pGood,sI,sJ] with z zu pz dI dJ
    obtain ⟨equ,ti,tj,mb⟩:=phys z zu
    have diff:DifferentiableAt ℝ F z:=(FS.contDiffAt (Uo.mem_nhds zu)).differentiableAt (by simp)
    have di:DifferentiableAt ℝ (θ i) z:=((axisRead 0).differentiableAt.sub (dI.comp _ PS.differentiableAt)).add (differentiableAt_const _)
    have dj:DifferentiableAt ℝ (θ j) (F z):=((axisRead 0).differentiableAt.sub (dJ.comp _ PS.differentiableAt)).add (differentiableAt_const _)
    refine ⟨ti,tj,equ,diff,dj,di,?_,?_,?_,pz⟩
    · intro u v
      rw [one_pow,one_mul]
      have e:chartB (G i) z u v=chartB (G j) (F z) (fderiv ℝ F z u) (fderiv ℝ F z v):=mb u v
      exact e.symm
    · exact c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (t j) 0 (F z) dJ
    · exact c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (t i) 0 z dI
  have done:=c30rTod5_the_actual_barrier_pressure_and_curvature_transport_need_only_the_two_open_physical_metric_rooms
    (G j) (G i) F q (p j) (p i) (θ j) (θ i) 1 1 0 zero_lt_one zero_lt_one (O j) (O i)
    (Oo j) (Oo i) oi oj (GS j) (GS i) (sym j) (sym i) (neg j) (neg i) (ofh j (F q) cj)
    (ofh i q ci) pF eq eqG
  simpa only [one_mul,qf,q] using done

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_barrier_height_in_another_true_installed_chart_gives_the_actual_solver_all_of_its_pressure_and_curvature
