import TOD6_OTHER_END_ACTUAL_C30R_FIXED_NUMERIC_DERIVATIVE_ON_AN_OPEN_REAL_TIME_INTERVAL_FORCES_THE_EXACT_TWO_SIDED_INCREMENT_WITH_THE_SAME_CENTER
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_BOX_SMALL_EXP_PRODUCTION_R2
import TOD6_ACTUAL_STATIONARY_EXP
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.on_an_actual_affine_null_clock_strip_the_whole_original_gaussian_null_radial_row_is_constant_in_physical_affine_radius_by_the_diagonal_Koszul_identity
    (H:ClassificationInput (M:=M) (S:=S))(p:M){E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j:ℝ×E→SpaceTimeModel)(d:ℝ)(dp:0<d)(O:Set E)(op:IsOpen O):
    let W:ℝ×E:=(1,0);let G:=coordTensor H.g p;let I:=Ioo (-d) d
    (∀z∈I×ˢO,j z∈(extChartAt STModel p).target ∧ ContDiffAt ℝ (1+1) j z ∧ immersionA G j z W=0)→
    (∀y∈O,immersionMetric G j (0,y) W W=0)→
      ∀z∈I×ˢO,immersionMetric G j z W W=0 ∧
         ∀w:ℝ×E,immersionMetric G j z w W=immersionMetric G j (0,z.2) w W:=by
  intro W G I reg nul
  have zero:(0:ℝ)∈I:=⟨neg_lt_zero.mpr dp,dp⟩
  have diff(w v:ℝ×E)(z:ℝ×E)(hz:z∈I×ˢO):DifferentiableAt ℝ (fun y=>immersionMetric G j y w v) z:=
    immersionMetric_diff (actualMetricJetAt H.g H.g_smooth p (j z) (reg z hz).1) (reg z hz).2.1 w v
  have formula(w:ℝ×E)(z:ℝ×E)(hz:z∈I×ˢO):
      immersionDM G j z W w W - immersionDM G j z w W W / 2=0:=by
    have k:=immersionA_koszul (actualMetricJetAt H.g H.g_smooth p (j z) (reg z hz).1)
      (actualWritten_lorentz_det_negative H.g H.lorentz p (reg z hz).1).ne
      (chartB_symm H.g H.lorentz p (j z)) (reg z hz).2.1 w W
    rw [(reg z hz).2.2,map_zero] at k;exact k.symm
  have time(w:ℝ×E)(y:E)(r:ℝ)(hy:y∈O)(hr:r∈I):HasDerivAt
      (fun t=>immersionMetric G j (t,y) w W) (immersionDM G j (r,y) W w W) r:=by
    let f:=fun u:ℝ×E=>immersionMetric G j u w W
    have dd:HasFDerivAt f (fderiv ℝ f (r,y)) (r,y):=(diff w W (r,y) ⟨hr,hy⟩).hasFDerivAt
    have dp:HasDerivAt (fun v:ℝ=>(v,y)) W r:=(hasDerivAt_id' r).prodMk (hasDerivAt_const r y)
    exact dd.comp_hasDerivAt r dp
  have null(z:ℝ×E)(hz:z∈I×ˢO):immersionMetric G j z W W=0:=by
    have dr (t:ℝ)(ht:t∈I):HasDerivAt (fun v=>immersionMetric G j (v,z.2) W W) 0 t:=by
      have f:=formula W (t,z.2) ⟨ht,hz.2⟩
      exact (time W z.2 t hz.2 ht).congr_deriv (by linarith)
    have eq:=actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval _ _ _ _ dr zero hz.1
    simpa only [nul z.2 hz.2,mul_zero,add_zero] using eq
  have nullDiff(z:ℝ×E)(hz:z∈I×ˢO)(w:ℝ×E):immersionDM G j z w W W=0:=by
    have eq:(fun s:ℝ×E=>immersionMetric G j s W W)=ᶠ[𝓝 z](fun _=>(0:ℝ)):=
      ((isOpen_Ioo.prod op).eventually_mem hz).mono null
    change fderiv ℝ (fun s:ℝ×E=>immersionMetric G j s W W) z w=0
    rw [eq.fderiv_eq];simp
  intro z hz
  refine ⟨null z hz,fun w=>?_⟩
  have dr(t:ℝ)(ht:t∈I):HasDerivAt (fun v=>immersionMetric G j (v,z.2) w W) 0 t:=by
    have f:=formula w (t,z.2) ⟨ht,hz.2⟩
    rw [nullDiff (t,z.2) ⟨ht,hz.2⟩ w,zero_div,sub_zero] at f
    exact (time w z.2 t hz.2 ht).congr_deriv f
  have eq:=actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval _ _ _ _ dr zero hz.1
  simpa only [mul_zero,add_zero] using eq
end
end EMClassification
#print axioms EMClassification.ClassificationInput.on_an_actual_affine_null_clock_strip_the_whole_original_gaussian_null_radial_row_is_constant_in_physical_affine_radius_by_the_diagonal_Koszul_identity
