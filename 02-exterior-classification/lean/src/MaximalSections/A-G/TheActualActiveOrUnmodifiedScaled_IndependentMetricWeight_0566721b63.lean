import C30RTod5TheActualNormalizedEvenPowerProfilesHaveExactlyTheMeasuredSignedBarrierSlopeInAllFourPhysicalCases
import C30RTod5TheActualInstalledScaledRatioMetricBuildsItsOwnWholeOpenBilinearPullbackGermForTheTrueCurvatureTransferR3
import C30RTod5TheSameActualOpenMetricAndSlopeGermPreservesBothOfTheirOriginalGraphPressureAndMeanCurvatureValuesR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- The strict physical curvature of the model-based ratios now
applies to the single rounded height that tests the old solution.
The installed and raw cases are identical after the actual
four-dimensional pullback, including the reversed ordinary clock. -/
theorem c30rTod5_the_same_old_even_barrier_in_a_true_scaled_active_or_raw_receiving_germ_gets_both_original_strict_curvatures_with_its_independent_physical_metric_weight
    (G Z:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (u:SpaceModel→ℝ)(h:ℝ→ℝ)(R:SpaceTimeModel→ℝ)
    (ε m ρ lo hi A k p σ t:ℝ)(ep:0<ε)(mp:0<m)(rp:0<z 1)
    (sig:σ=1 ∨ σ=-1)(extreme:Bool)
    (O D:Set SpaceTimeModel)(Oo:IsOpen O)(Do:IsOpen D)(zD:z∈D)(Fz:F z∈O)
    (fc:ContDiffOn ℝ ∞ F D)(gc:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (gs:∀x∈O,(G x).transpose=G x)(gd:∀x∈O,(G x).det<0)
    (ju:IsUnit (actualChartJacobian F z).det)
    (C:Set SpaceModel)(Co:IsOpen C)(Cz:(actualAxisRepack (F z)).2∈C)
    (uc:ContDiffOn ℝ 2 u C)
    (Zread:Z=ᶠ[𝓝 z] fun w=>(m⁻¹^2) •
      ((actualChartJacobian F w).transpose*G (F w)*actualChartJacobian F w))
    (rC:ContinuousAt (R∘F) z)(rvalid:R (F z)-ρ∈Ioo lo hi):
    let a:=fun b:Bool=>if b then (1:ℝ) else -1
    let power:=if extreme then -p else p
    let q:=if extreme then k else -k
    let c:=if extreme then ε*σ else σ
    let ζ:=if extreme then ε^(1-p) else ε^p
    let sl:=fun b w (i:Ix3)=>if i=0 then
      (if extreme then c30rTod5DegenerateScaledPowerSlope k p (a b*ζ) (w 1)
       else c30rTod5ActualNondegenerateScaledPowerSlope k p (a b*ζ) (w 1)) else 0
    EqOn h (fun y=>A+q*(ρ+y)^power) (Ioo lo hi)→
    (∀ᶠ w in 𝓝 z,c*(F w) 0=w 0+t ∧ R (F w)=ε*w 1 ∧
      u (actualAxisRepack (F w)).2=h (R (F w)-ρ))→
    (∀b,0<stationaryGraphPressure Z (sl b) z)→
    chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl true)) z<0→
    0<chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl false)) z→
    let U:=fun b y=>a b*u y
    0<stationaryGraphPressure G (c30rHeightSlope (U true)) (F z) ∧
    0<stationaryGraphPressure G (c30rHeightSlope (U false)) (F z) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope (U true))) (F z)<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope (U false))) (F z):=by
  intro a power q c ζ sl exactHeight read pressure upper lower U
  let J:=actualChartJacobian F
  let H:Cov2:=fun w=>(m⁻¹^2) • ((J w).transpose*G (F w)*J w)
  let v:=fun b (y:SpaceModel)=>(c*(a b*q)*ε^power)*(y 0)^power
  let opp:=fun b:Bool=>if σ=1 then b else !b
  have S₀:σ≠0:=by rcases sig with h|h <;> rw [h] <;> norm_num
  have c₀:c≠0:=by
    dsimp only [c]
    split
    · exact mul_ne_zero ep.ne' S₀
    · exact S₀
  obtain ⟨P,Po,zP,_,_,hS,hs,hd,readMetric⟩:=
    c30rTod5_the_literal_scaled_original_metric_builds_its_own_open_curvature_comparison_germ
      G F z m mp O D Oo Do zD Fz fc gc gs gd ju
  have vP:∀b,ContDiffOn ℝ 2 (v b) {x:SpaceModel|0<x 0}:=
    fun b=>(c30rTod5_the_same_normalized_power_height_is_smooth_in_its_real_open_positive_radial_chart _ _).of_le (by simp)
  have Av:IsOpen {x:SpaceModel|0<x 0}:=(EuclideanSpace.proj (0:Ix3):SpaceModel→L[ℝ]ℝ).continuous.isOpen_preimage _ isOpen_Ioi
  have vz:(actualAxisRepack z).2∈{x:SpaceModel|0<x 0}:=rp
  have up:∀b,ContDiffOn ℝ 2 (U b) C:=fun _=>contDiffOn_const.mul uc
  have F2:ContDiffAt ℝ (1+1) F z:=(fc.contDiffAt (Do.mem_nhds zD)).of_le (by norm_num)
  have clocks:∀b,c30rTod5TrueComparisonClock (v b) 0=ᶠ[𝓝 z]
      fun w=>c*c30rTod5TrueComparisonClock (U b) 0 (F w)+(c*(a b*A)-t):=
    fun b=>c30rTod5_the_late_active_or_retained_chart_writes_the_unrounded_normalized_power_of_the_same_even_comparison_on_an_open_germ
      F z R u h ρ ε lo hi A q power c t ep rC rp rvalid exactHeight read (a b)
  have direction(b:Bool):c30rHeightSlope (v b)=ᶠ[𝓝 z]sl (opp b):=by
    filter_upwards [(axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds rp)] with w hw
    cases ext:extreme
    · have f:=c30rTod5_the_true_nondegenerate_power_coefficient_reads_exactly_both_scaled_slopes_in_the_actual_time_orientation ε k p σ (a b) w hw
      dsimp only [v,c,power,q,ζ,sl] at *
      simp only [ext,if_false,Bool.false_eq_true]
      rw [f]
      rcases sig with h|h <;> cases b <;> norm_num [h,opp,a]
    · have f:=c30rTod5_the_true_extreme_power_coefficient_reads_exactly_both_scaled_slopes_after_the_real_time_dilation ε k p σ (a b) ep w hw
      dsimp only [v,c,power,q,ζ,sl] at *
      simp only [ext,if_true]
      rw [f]
      rcases sig with h|h <;> cases b <;> norm_num [h,opp,a]
  have eq(b:Bool):=
    c30rTod5_the_same_open_metric_and_slope_have_the_identical_written_graph_pressure_and_actual_mean_curvature
      H Z (c30rHeightSlope (v b)) (sl (opp b)) z Zread.symm (direction b)
  have Pz:∀b,0<stationaryGraphPressure H (c30rHeightSlope (v b)) z:=
    fun b=>(eq b).1.symm ▸ pressure (opp b)
  apply c30rTod5_the_two_real_scaled_graph_heights_with_their_oriented_affine_clock_germs_pay_the_old_strict_curvature_and_pressure
    G H F z U v m c (fun b=>c*(a b*A)-t) mp c₀ O P Oo Po zP Fz gc hS gs hs gd hd C _ Co Av Cz vz up vP F2 readMetric clocks Pz
  constructor
  · intro cP
    have sign₁:σ=1:=by
      rcases sig with h|h
      · exact h
      · exfalso
        have: c<0:=by simp only [c,h];split <;> nlinarith only [ep]
        exact (not_lt_of_ge cP.le) this
    change chartVectorDivergence H (stationaryGraphNormalCoord H (c30rHeightSlope (v true))) z<0 ∧
      0<chartVectorDivergence H (stationaryGraphNormalCoord H (c30rHeightSlope (v false))) z
    rw [(eq true).2,(eq false).2]
    simpa only [opp,sign₁,if_true] using And.intro upper lower
  · intro cN
    have sign₁:σ=-1:=by
      rcases sig with h|h
      · exfalso
        have:0<c:=by simp only [c,h];split <;> nlinarith only [ep]
        exact (not_lt_of_ge cN.le) this
      · exact h
    change 0<chartVectorDivergence H (stationaryGraphNormalCoord H (c30rHeightSlope (v true))) z ∧
      chartVectorDivergence H (stationaryGraphNormalCoord H (c30rHeightSlope (v false))) z<0
    rw [(eq true).2,(eq false).2]
    simpa [opp,sign₁,show (-1:ℝ)≠1 by norm_num] using And.intro lower upper

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_even_barrier_in_a_true_scaled_active_or_raw_receiving_germ_gets_both_original_strict_curvatures_with_its_independent_physical_metric_weight
