import C30RSeatSpin.OriginalADMLogTransport
import integration_tod3.SpinActualTheOriginalGraphWeakMixedHeightAndFirstMetricJetAlreadyForceAnExponentiallyIntegrableGrowingDiracError

/-! All non-graph rows of the native first-jet weighted Dirac estimate
come from the original mass and its physical Ernst and optical metric.
Only the genuine horizontal graph's own slope and first slope derivative
remain for the conformal metric calculation. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry RestNewton
open scoped Topology ContDiff Manifold Matrix
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem literal_spatial_optical_metric_is_smooth_at_every_original_ADM_point
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (x:SpaceModel) (late:O.productRadius<‖x‖) (i j:Ix3) :
    ContDiffAt ℝ ∞ (fun y=>restActualPhysicalOrbitMetric O.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) i j) x := by
  let C:=O.A.toPhysicalChart
  let w:=restTimeWrittenSlice τ
  let U:Set SpaceModel:={z|O.productRadius<‖z‖}
  have op:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have ws:ContDiff ℝ ∞ w:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have wV:MapsTo w U O.V:=fun z hz=>(O.simultaneousCut z hz).1
  have g (a b:Ix4) : ContDiffAt ℝ ∞ (fun y=>C.metric (w y) a b) x:=
    (((C.metricSmooth a b).comp ws.contDiffOn wV) x late).contDiffAt (op.mem_nhds late)
  exact ((g 0 0).neg.mul (g i.succ j.succ)).add ((g 0 i.succ).mul (g 0 j.succ))

theorem weak_power_cost_of_one_actual_logarithm (r K W:ℝ) (n:ℕ) (rp:0<r) (kn:0≤K)
    (price:1+Real.log r ≤ W*r^(1/24:ℝ)) :
    K*((1+Real.log r)/r^n) ≤ (K*W)*r^(-(n:ℝ)+1/24) := by
  have h:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right price (pow_nonneg rp.le n)) kn
  convert h using 1
  rw [Real.rpow_add rp,Real.rpow_neg rp.le,Real.rpow_natCast]
  ring

theorem true_log_lapse_first_jet_pays_the_uniform_physical_gradient
    (L:SpaceModel→ℝ) (y:SpaceModel) (mp:0<μ) (lp:0<L y) (dif:DifferentiableAt ℝ L y)
    (rp:0<‖y‖) (A K:ℝ) (ap:0≤A) (kn:0≤K) (size:L y≤A*‖y‖)
    (prices:∀i:Ix3,|graphDir (endUnitAxis i) (Real.log ∘ L) y-y i/‖y‖^2|≤K*((1+Real.log (‖y‖/μ))/‖y‖^2)) :
    ∀i:Ix3,|graphDir (endUnitAxis i) L y|≤A*(1+K/μ) := by
  let r:=‖y‖
  have hlog:1+Real.log (r/μ)≤r/μ:=by linarith only [Real.log_le_sub_one_of_pos (div_pos rp mp)]
  have dlog:HasFDerivAt (Real.log ∘ L) ((L y)⁻¹ • fderiv ℝ L y) y:=
    (Real.hasDerivAt_log lp.ne').comp_hasFDerivAt y dif.hasFDerivAt
  intro i
  let u:=graphDir (endUnitAxis i) (Real.log ∘ L) y
  have coord:|y i|≤r:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have b₁:|y i/r^2|≤1/r:=by
    rw [abs_div,abs_of_nonneg (sq_nonneg r)]
    exact (div_le_div_of_nonneg_right coord (sq_nonneg _)).trans_eq (by field_simp [rp.ne'])
  have b₂:|u-y i/r^2|≤(K/μ)/r:=by
    calc
      _≤K*((1+Real.log (r/μ))/r^2):=prices i
      _≤K*((r/μ)/r^2):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (sq_nonneg _)) kn
      _=(K/μ)/r:=by field_simp [rp.ne',mp.ne']
  have ub:|u|≤(1+K/μ)/r:=by
    calc |u|=|u-y i/r^2+y i/r^2|:=by rw [sub_add_cancel]
         _≤|u-y i/r^2|+|y i/r^2|:=abs_add_le _ _
         _≤(K/μ)/r+1/r:=add_le_add b₂ b₁
         _=(1+K/μ)/r:=by ring
  have rel:graphDir (endUnitAxis i) L y=L y*u:=by
    change (fderiv ℝ L y) _=L y*(fderiv ℝ (Real.log ∘ L) y) _
    rw [dlog.fderiv]
    simp [lp.ne']
  rw [rel,abs_mul,abs_of_pos lp]
  exact (mul_le_mul size ub (abs_nonneg _) (mul_nonneg ap rp.le)).trans_eq (by dsimp [r];field_simp [rp.ne'])

theorem original_ADM_pays_every_non_graph_weak_power_row_on_each_escaping_filter
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) {X:Type*} {f:Filter X} (pt:X→SpaceModel)
    (far:Tendsto (fun z=>‖pt z‖) f atTop) :
    let L:=trueOuterErnstLapse H τ O
    let γ:=fun y=>restActualPhysicalOrbitMetric O.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    ∃ C≥0,∀ᶠz in f,let y:=pt z; let r:=‖y‖
      (0<L y ∧ DifferentiableAt ℝ L y ∧ |L y|≤C*r ∧
       (∀k:Ix3,|graphDir (endUnitAxis k) L y|≤C*r^(1/24:ℝ)) ∧
       ∀i j:Ix3,DifferentiableAt ℝ (fun x=>γ x i j) y ∧
         |γ y i j-(1:SpinRealMatrix) i j|≤C*r^(-(2:ℝ)+1/24) ∧
         ∀k:Ix3,|graphDir (endUnitAxis k) (fun x=>γ x i j) y|≤C*r^(-(3:ℝ)+1/24)) := by
  intro L γ
  let μ:=O.sameADMMass
  let A:=μ⁻¹+1
  have ap:0≤A:=by dsimp [A];positivity
  obtain ⟨W,wp,logs⟩:=actual_outer_log_power_bounded_by_any_small_power 1 (1/24) (by norm_num)
  obtain ⟨R,K,kn,price⟩:=true_original_end_pays_the_cartesian_log_lapse_and_raw_orbit_metric_first_jets H τ O mp
  obtain ⟨R₀,rr,nz⟩:=original_nonzero_positive_ernst_tail H τ O mp
  have limit:=original_measured_lapse_calibration H τ O mp pt far
  let B:=A*(1+K/μ)
  let C:=max (max A B) (K*W)
  have la:A≤C:=(le_max_left _ _).trans (le_max_left _ _)
  have lb:B≤C:=(le_max_right _ _).trans (le_max_left _ _)
  have lg:K*W≤C:=le_max_right _ _
  refine ⟨C,ap.trans la,?_⟩
  filter_upwards [far.eventually_gt_atTop R,far.eventually_gt_atTop R₀,far.eventually_ge_atTop 1,
    limit.eventually_le_const (lt_add_one μ⁻¹)] with z l₁ l₂ r1 lim
  let y:=pt z
  let r:=‖y‖
  have rp:0<r:=zero_lt_one.trans_le r1
  obtain ⟨p,s⟩:=nz y l₂.le
  have da:DifferentiableAt ℝ L y:=s.differentiableAt (by simp)
  have sz:L y≤A*r:=(div_le_iff₀ rp).mp lim
  have native:=price y l₁
  have grad:=true_log_lapse_first_jet_pays_the_uniform_physical_gradient L y mp p da rp A K ap kn sz native.1
  have power:1≤r^(1/24:ℝ):=Real.one_le_rpow r1 (by norm_num)
  have lb₀:0≤B:=mul_nonneg ap (by dsimp only [μ] at *;positivity)
  have weak (n:ℕ) : K*((1+Real.log r)/r^n)≤C*r^(-(n:ℝ)+1/24):=
    (weak_power_cost_of_one_actual_logarithm r K W n rp kn (by simpa only [pow_one] using logs r r1)).trans
      (mul_le_mul_of_nonneg_right lg (Real.rpow_nonneg rp.le _))
  refine ⟨p,da,(abs_of_pos p) ▸ sz.trans (mul_le_mul_of_nonneg_right la rp.le),
    fun k=>(grad k).trans ((le_mul_of_one_le_right lb₀ power).trans (mul_le_mul_of_nonneg_right lb (Real.rpow_nonneg rp.le _))),?_⟩
  intro i j
  have data:=native.2 i j
  refine ⟨(literal_spatial_optical_metric_is_smooth_at_every_original_ADM_point H τ O y (rr.trans l₂) i j).differentiableAt (by simp),?_,?_⟩
  · simpa only [γ,restActualOrbitDelta,Matrix.one_apply,Nat.cast_ofNat] using data.1.trans (weak 2)
  · intro k
    simpa only [Nat.cast_ofNat] using (data.2 k).trans (weak 3)

#print axioms original_ADM_pays_every_non_graph_weak_power_row_on_each_escaping_filter
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin