import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_SMOOTH_R6
import TOD6_OTHER_END_ACTUAL_CONTINUOUS_DERIVATIVE_FIXED_LIMIT_CHAIN
import TOD6_OTHER_END_ACTUAL_NATIVE_METRIC_BOTH_LIMITS_ANY_FILTER_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_JOINT_METRIC_SKEW_FIRST_PRICE_R6
open Set Filter Function EMClassification.Tod4
open scoped Topology Manifold Matrix ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual spatial field carrying the inward L or *L pairing,
in the original fixed end coordinates, pays the needed first
derivative decay. The bound is local in the genuine limiting
matrix pair and applies to the whole sufficiently far tail. -/
theorem OriginalKIDEndContext.other_end_actual_native_raised_time_row_first_price
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) (i : Ix3) :
    let U := fun x => otherEndNativeRaisedTimeRow s dual i
      (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x)
    ∃ R : ℝ, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      DifferentiableAt ℝ U x ∧ ‖fderiv ℝ U x‖ ≤ C*‖x‖^(-1-Q.selectedEnd.exponent) := by
  intro U
  let G : SpaceModel → OtherEndNativeArray × OtherEndNativeArray := fun x => (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x)
  let l := comap (fun x : SpaceModel => ‖x‖) atTop
  have hX : Tendsto (fun x : SpaceModel => ‖x‖) l atTop :=
    tendsto_comap_iff.mp (tendsto_id : Tendsto id l l)
  obtain ⟨R,_,C,hC,A,hL⟩ := Q.other_end_actual_native_skew_uniform_values_and_derivative
  have hAL := other_end_actual_uniform_radial_price_to_tendsto
    Q.normOriginalKIDSkewVec A Q.selectedEnd.exponent C (R+1) Q.selectedEnd.af.1
    (fun y hy => (hL y ((lt_add_of_pos_right R zero_lt_one).trans hy)).2.2.1)
  have hF (i j : Ix4) : Tendsto (fun x => Q.actualOtherEndNativeKillingSkewMatrix x i j)
      l (𝓝 (A (i,j))) := ((continuous_apply (i,j)).tendsto A).comp hAL
  have hgm := (Q.actual_other_end_both_native_metric_limits_on_filter l id hX).1
  let p : OtherEndNativeArray × OtherEndNativeArray := (ηLorentzFour,fun i j => A (i,j))
  have hp : Tendsto G l (𝓝 p) :=
    (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hgm i))).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hF i)))
  let S : Set (OtherEndNativeArray × OtherEndNativeArray) := {q | (Matrix.of q.1 : FourMatrix).det < 0}
  have hOpen : IsOpen S := by
    apply isOpen_lt _ continuous_const
    change Continuous (fun q : OtherEndNativeArray × OtherEndNativeArray => (Matrix.of q.1 : FourMatrix).det)
    simp only [Matrix.det_apply']
    fun_prop
  have hpS : p ∈ S := by change ηLorentzFour.det < 0; rw [ηLorentzFour_det]; norm_num
  let F := otherEndNativeRaisedTimeRow s dual i
  have hS : ContDiffOn ℝ ∞ F S := other_end_actual_native_raised_time_row_smooth_on_lorentz_matrices s dual i
  have hNear : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ F y := by
    filter_upwards [hOpen.mem_nhds hpS] with y hy
    exact (hS.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
  have hD : ContinuousAt (fun y => ‖fderiv ℝ F y‖) p :=
    ((hS.contDiffAt (hOpen.mem_nhds hpS)).fderiv_right (m:=0) (by simp)).continuousAt.norm
  obtain ⟨d,hd,K,hK,hAlg⟩ := other_end_actual_continuous_derivative_near_fixed_limit_pays_chain (X:=SpaceModel) F p hNear hD
  have hBall : ∀ᶠ x in l, G x ∈ Metric.ball p d := hp (Metric.ball_mem_nhds _ hd)
  obtain ⟨T,hT⟩ : ∃ T : ℝ, ∀ x : SpaceModel, T ≤ ‖x‖ → G x ∈ Metric.ball p d := by
    rw [Filter.eventually_comap] at hBall
    obtain ⟨T,hT⟩ := eventually_atTop.mp hBall
    exact ⟨T,fun x hx => hT (‖x‖) hx x rfl⟩
  obtain ⟨r,_,B,hB,hPrice⟩ := Q.other_end_actual_native_joint_metric_skew_first_price
  refine ⟨max T r,K*B,mul_pos hK hB,?_⟩
  intro x hx
  obtain ⟨hG,hGB⟩ := hPrice x ((le_max_right T r).trans_lt hx)
  have h := hAlg G x (hT x ((le_max_left T r).trans hx.le)) _ hG hGB
  change DifferentiableAt ℝ (F ∘ G) x ∧ ‖fderiv ℝ (F ∘ G) x‖ ≤ (K*B)*‖x‖^(-1-Q.selectedEnd.exponent)
  rw [mul_assoc]
  exact h

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_raised_time_row_first_price