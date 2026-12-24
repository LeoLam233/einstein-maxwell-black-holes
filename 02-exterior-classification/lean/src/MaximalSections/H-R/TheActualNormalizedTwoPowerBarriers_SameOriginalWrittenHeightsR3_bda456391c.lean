import C30RTod5TheActualScaledPowerBarriersKeepTheOldUpperAndLowerComparisonSignsForEitherOriginalPhysicalTimeOrientationR2
import C30RTod5TheActualSolvedFillingReceivesTheSamePhysicalBarrierPressureAndCurvatureInItsOwnNativeChartFromAnyTrueTerminalOrOriginalRoomR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
/-- A computation in the received four-dimensional scaled room proves
the strict upper and lower inequalities for the two actual same old
graph heights. Point pressure gives open positive pressure by actual
continuity; the clock germs themselves supply all conormal identities
and no independent normal field has to be guessed. -/
theorem c30rTod5_the_two_real_scaled_graph_heights_with_their_oriented_affine_clock_germs_pay_the_old_strict_curvature_and_pressure
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (u v:Bool→SpaceModel→ℝ)(a c:ℝ)(d:Bool→ℝ)
    (ap:0<a)(cp:c≠0)
    (O P:Set SpaceTimeModel)(Oo:IsOpen O)(Po:IsOpen P)(zP:z∈P)(Fz:F z∈O)
    (gf:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)(hf:∀i j,ContDiffOn ℝ ∞ (fun x=>H x i j) P)
    (sg:∀x∈O,(G x).transpose=G x)(sh:∀x∈P,(H x).transpose=H x)
    (dg:∀x∈O,(G x).det<0)(dh:∀x∈P,(H x).det<0)
    (A B:Set SpaceModel)(Ao:IsOpen A)(Bo:IsOpen B)
    (Fu: (actualAxisRepack (F z)).2∈A)(gv:(actualAxisRepack z).2∈B)
    (us:∀ b,ContDiffOn ℝ 2 (u b) A)(vs:∀ b,ContDiffOn ℝ 2 (v b) B)
    (F₂:ContDiffAt ℝ (1+1) F z)
    (openMetric:∀ᶠ w in 𝓝 z,w∈P ∧ F w∈O ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F w) ∧
      DifferentiableAt ℝ F w ∧
      ∀e f,chartB G (F w) (fderiv ℝ F w e) (fderiv ℝ F w f)=a^2*chartB H w e f)
    (clock:∀b,c30rTod5TrueComparisonClock (v b) 0=ᶠ[𝓝 z]
      fun w=>c*c30rTod5TrueComparisonClock (u b) 0 (F w)+d b):
    let p(b:Bool):GraphSlopeField:=c30rHeightSlope (u b)
    let q(b:Bool):GraphSlopeField:=c30rHeightSlope (v b)
    (∀b,0<stationaryGraphPressure H (q b) z)→
    (let k(b:Bool):ℝ:=chartVectorDivergence H (stationaryGraphNormalCoord H (q b)) z;
      (0<c→k true<0 ∧ 0<k false)∧(c<0→0<k true ∧ k false<0))→
    0<stationaryGraphPressure G (p true) (F z) ∧
    0<stationaryGraphPressure G (p false) (F z) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p true)) (F z)<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p false)) (F z):=by
  intro p q pr law
  let PS:SpaceTimeModel→L[ℝ]SpaceModel:=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  have slope (f:SpaceModel→ℝ)(w:SpaceTimeModel)(hs:ContDiffAt ℝ 2 f (PS w))(i:Ix3):
      DifferentiableAt ℝ (fun z=>c30rHeightSlope f z i) w:=by
    let E:(SpaceModel→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)
    change DifferentiableAt ℝ (E∘fderiv ℝ f∘PS) w
    have f₁:ContDiffAt ℝ 1 (fderiv ℝ f) (PS w):=hs.fderiv_right (by norm_num [minSmoothness])
    exact (E.differentiableAt.comp _ (f₁.differentiableAt (by norm_num))).comp _ PS.differentiableAt
  have dpu(b:Bool)(i:Ix3):DifferentiableAt ℝ (fun x=>p b x i) (F z):=
    slope (u b) (F z) ((us b).contDiffAt (Ao.mem_nhds Fu)) i
  have dqv(b:Bool)(i:Ix3):DifferentiableAt ℝ (fun x=>q b x i) z:=
    slope (v b) z ((vs b).contDiffAt (Bo.mem_nhds gv)) i
  have inv(m n:Ix4):ContinuousAt (fun w=>(H w)⁻¹ m n) z:=
    (actualMatrix_inverse_coefficient_contDiffOn P H hf (fun w wo=>(dh w wo).ne) m n).continuousOn.continuousAt
      (Po.mem_nhds zP)
  have sumC : ∀ (s:Finset Ix3)(f:Ix3→SpaceTimeModel→ℝ),
      (∀m∈s,ContinuousAt (f m) z)→ContinuousAt (fun w=>∑m∈s,f m w) z:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>intro f _;simpa only [Finset.sum_empty] using (continuousAt_const:ContinuousAt (fun _ : SpaceTimeModel=>(0:ℝ)) z)
    | @insert m s H IH=>
      intro f hh
      simp only [Finset.sum_insert H]
      exact (hh m (Finset.mem_insert_self _ _)).add (IH f (fun m h=>hh m (Finset.mem_insert_of_mem h)))
  have openPress(b:Bool):∀ᶠ w in 𝓝 z,0<stationaryGraphPressure H (q b) w:=by
    have slopeC (i:Ix3):ContinuousAt (fun w=>q b w i) z:=(dqv b i).continuousAt
    have sum₁:ContinuousAt (fun w=>∑m:Ix3,(H w)⁻¹ 0 m.succ*q b w m) z:=
      sumC Finset.univ _ (fun m _=>(inv 0 m.succ).mul (slopeC m))
    have sum₂:ContinuousAt (fun w=>∑m:Ix3,∑n:Ix3,(H w)⁻¹ m.succ n.succ*q b w m*q b w n) z:=
      sumC Finset.univ _ (fun m _=>sumC Finset.univ _ (fun n _=>((inv m.succ n.succ).mul (slopeC m)).mul (slopeC n)))
    have Q:ContinuousAt (stationaryGraphPressure H (q b)) z:=
      (((continuousAt_const.sub (inv 0 0)).add (continuousAt_const.mul sum₁)).sub sum₂)
    exact Q.eventually (Ioi_mem_nhds (pr b))
  have uNear:∀ᶠ w in 𝓝 z,PS (F w)∈A:=
    (PS.continuous.continuousAt.comp F₂.continuousAt).preimage_mem_nhds (Ao.mem_nhds Fu)
  have vNear:∀ᶠ w in 𝓝 z,PS w∈B:=
    PS.continuous.continuousAt.preimage_mem_nhds (Bo.mem_nhds gv)
  have clockD(f:SpaceModel→ℝ)(w:SpaceTimeModel)(df:DifferentiableAt ℝ f (PS w)):
      DifferentiableAt ℝ (c30rTod5TrueComparisonClock f 0) w:=
    ((axisRead 0).differentiableAt.sub (df.comp _ PS.differentiableAt)).add (differentiableAt_const _)
  refine c30rTod5_the_two_physical_upper_lower_barriers_pull_their_strict_actual_prices_back_to_the_old_chart_in_either_signed_time
    G H F z p q (fun b=>c30rTod5TrueComparisonClock (u b) 0) (fun b=>c30rTod5TrueComparisonClock (v b) 0)
    a c d ap cp O P Oo Po zP Fz gf hf sg sh dg dh dpu dqv F₂ clock ?_ law
  intro b
  filter_upwards [openMetric,uNear,vNear,openPress b] with w hw hu hv hq
  obtain ⟨wp,Fw,L,Fd,B⟩:=hw
  have du:DifferentiableAt ℝ (u b) (PS (F w)):=
    ((us b).contDiffAt (Ao.mem_nhds hu)).differentiableAt (by norm_num)
  have dv:DifferentiableAt ℝ (v b) (PS w):=
    ((vs b).contDiffAt (Bo.mem_nhds hv)).differentiableAt (by norm_num)
  exact ⟨wp,Fw,L,Fd,clockD _ _ du,clockD _ _ dv,B,
    c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (u b) 0 (F w) du,
    c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (v b) 0 w dv,hq⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_real_scaled_graph_heights_with_their_oriented_affine_clock_germs_pay_the_old_strict_curvature_and_pressure
