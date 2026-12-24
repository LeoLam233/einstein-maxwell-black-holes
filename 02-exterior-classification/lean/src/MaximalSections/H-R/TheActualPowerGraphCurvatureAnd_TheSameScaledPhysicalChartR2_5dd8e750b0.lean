import C30RTod5TheActualPowerGraphConormalKeepsItsTruePressureAndFutureNormalUnderTheSamePhysicalScaledRechartR2
import NULL_AREA_PHYSICAL_DIVERGENCE_RECHART_R2
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3
import TOD6_WAVE_CHART_LINEAR

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- Dividing the physical metric by a fixed squared unit does not
change its written divergence. Its actual volume density, including
the inverse in the mean curvature, cancels this constant exactly. -/
theorem c30rTod5_the_actual_written_divergence_cancels_one_positive_constant_metric_scale
    (G:Cov2)(V:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)(a:ℝ)(ap:0<a)
    (jg:MetricJetAt G z)(sy:(G z).transpose=G z)(d:(G z).det<0)
    (jv:DifferentiableAt ℝ V z) :
    chartVectorDivergence (fun w=>a^2 • G w) V z=chartVectorDivergence G V z:=by
  let H:Cov2:=fun w=>a^2 • G w
  let k:ℝ:=a^4
  have kp:0<k:=pow_pos ap _
  have hv (i:Ix4):DifferentiableAt ℝ (fun w=>V w i) z:=
    (axisRead i).differentiableAt.comp z jv
  have hd(w:SpaceTimeModel):(H w).det=k^2*(G w).det:=by
    dsimp only [H,k]
    rw [Matrix.det_smul]
    have n:Fintype.card Ix4=4:=rfl
    rw [n]
    ring
  have DN:(H z).det<0:=by rw [hd];exact mul_neg_of_pos_of_neg (sq_pos_of_pos kp) d
  have SY:(H z).transpose=H z:=by simp [H,sy]
  have JH:MetricJetAt H z:=by
    intro i j
    exact (jg i j).const_mul (a^2)
  have read(w:SpaceTimeModel):chartVolumeDensity H w=k*chartVolumeDensity G w:=by
    unfold chartVolumeDensity
    rw [hd,abs_mul,abs_of_nonneg (sq_nonneg k),Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq kp.le]
  have wg:=chartVolume_weighted_actual G V z jg sy d hv
  have wh:=chartVolume_weighted_actual H V z JH SY DN hv
  have rate:chartWeightedDivergence (chartVolumeDensity H) V z=
      k*chartWeightedDivergence (chartVolumeDensity G) V z:=by
    unfold chartWeightedDivergence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have js: DifferentiableAt ℝ (fun w=>chartVolumeDensity G w*V w i) z:=
      (chartVolume_differentiable G z jg d).mul (hv i)
    have eq:(fun w=>chartVolumeDensity H w*V w i)=
        (fun w=>k*(chartVolumeDensity G w*V w i)):=by
      funext w
      rw [read]
      ring
    rw [eq]
    unfold chartPartial
    rw [(js.hasFDerivAt.const_mul k).fderiv]
    rfl
  rw [wh,wg,read,←mul_assoc] at rate
  have kρ:0<k*chartVolumeDensity G z:=mul_pos kp (Real.sqrt_pos.2 (abs_pos.2 d.ne))
  exact mul_left_cancel₀ kρ.ne' rate

/-- The true pressure and full four-dimensional mean curvature
refer to the same graph in the installed and scaled charts.
The graph normal is transported on a genuine open germ, at its own
positive physical scale; no independent tensor or unit normal is
introduced at the barrier point. -/
theorem c30rTod5_the_actual_scaled_power_graph_keeps_pressure_and_four_dimensional_curvature_under_the_same_physical_rechart
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (p q:GraphSlopeField)(a c:ℝ)(ap:0<a)(cp:0<c)
    (fF:ContDiffAt ℝ (1+1) F z)
    (J₀:SpaceTimeModel≃L[ℝ]SpaceTimeModel)(j₀:J₀.toContinuousLinearMap=fderiv ℝ F z)
    (conn:ConnectionMap (fun w=>a^2 • H w) G F z)
    (jh:MetricJetAt H z)(sh:(H z).transpose=H z)(dh:(H z).det<0)
    (vh:DifferentiableAt ℝ (stationaryGraphNormalCoord H q) z)
    (vg:DifferentiableAt ℝ (stationaryGraphNormalCoord G p) (F z))
    (read:∀ᶠ w in 𝓝 z,∃J K:Matrix Ix4 Ix4 ℝ,
      J*K=1 ∧ ((G (F w))⁻¹).transpose=(G (F w))⁻¹ ∧
      ((H w)⁻¹).transpose=(H w)⁻¹ ∧
      (H w)⁻¹=a^2 • (K*((G (F w))⁻¹)*K.transpose) ∧
      actualFillingTimeGraphConormal (q w)=
        c • J.transpose.mulVec (actualFillingTimeGraphConormal (p (F w))) ∧
      (∀(v:SpaceTimeModel)(i:Ix4),(fderiv ℝ F w v) i=J.mulVec (fun j=>v j) i) ∧
      0<stationaryGraphPressure H q w):
    0<stationaryGraphPressure G p (F z) ∧
    chartVectorDivergence H (stationaryGraphNormalCoord H q) z=
      a*chartVectorDivergence G (stationaryGraphNormalCoord G p) (F z):=by
  have localRead:∀ᶠ w in 𝓝 z,0<stationaryGraphPressure G p (F w) ∧
      a • stationaryGraphNormalCoord G p (F w)=fderiv ℝ F w (stationaryGraphNormalCoord H q w):=by
    filter_upwards [read] with w hw
    obtain ⟨J,K,jk,sg,sh,M,C,R,pp⟩:=hw
    obtain ⟨P,_,v⟩:=
      c30rTod5_the_actual_scaled_graph_pressure_and_normal_transport_with_only_the_literal_conormal_and_the_same_metric_scale
        G H (F w) w p q J K a c ap cp jk sg sh M C pp
    refine ⟨P,?_⟩
    ext i
    rw [R]
    exact (congrFun v i).symm
  let V:=stationaryGraphNormalCoord H q
  let W:=stationaryGraphNormalCoord G p
  have gW:(fun w=>a • W w)∘F=ᶠ[𝓝 z] (fun w=>fderiv ℝ F w (V w)):=
    localRead.mono (fun _ h=>h.2)
  have hh:=c30rTod5_the_actual_written_divergence_cancels_one_positive_constant_metric_scale H V z a ap jh sh dh vh
  have eq:=chartVectorDivergence_rechart
    (V:=V) (V':=fun w=>a • W w) fF conn vh (vg.const_smul a) gW J₀ j₀
  rw [nullArea_chartDivergence_const_smul G vg a,hh] at eq
  exact ⟨(mem_of_mem_nhds localRead).1,eq.symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_written_divergence_cancels_one_positive_constant_metric_scale
#print axioms EMClassification.Tod4.c30rTod5_the_actual_scaled_power_graph_keeps_pressure_and_four_dimensional_curvature_under_the_same_physical_rechart
