import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_ELECTRIC_ENERGY_IS_ONE_GLOBAL_INVERSE_MASS_SQUARED_ON_THE_WHOLE_TRUE_ATLAS_AND_BUILDS_ITS_SINGLE_RAW_ROUND_DEVELOPMENT_M57

/-! The radius scale of an intrinsically classified end is its measured ADM
mass.  It is enough to read the actual induced Gram and the differential of the
same scalar in the true (possibly oppositely oriented) ADM chart, even if none
of the current source atlas charts is literally that chart.  All three columns
and the factor of radius are generated from the true overlap differential. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9800000

theorem kn_actual_a_genuine_original_end_chart_and_its_two_measured_tails_identify_the_intrinsic_cone_radius_scale_with_the_true_ADM_mass_without_a_moving_frame_registration
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (A:ActualSpatialMetricAtlas B) (e:OpenPartialHomeomorph B SpaceModel) (x:ℝ→SpaceModel)
    (u:B→ℝ) (μ L:ℝ) (mp:0<μ) (lp:0<L) (valid:∀ᶠr:ℝ in atTop,x r∈e.target)
    (ac:∀q,ContMDiffOn CutModel CutModel ∞ (A.chart q) (A.chart q).source)
    (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (us:∀q,ContDiffOn ℝ ∞ (u ∘ (A.chart q).symm) (A.chart q).target)
    (law:∀q y,y∈(A.chart q).target→(∑i:Ix3,normCutSpatialPartial (u ∘ (A.chart q).symm) y i*
        actualRecoveryGradient (A.metric q) (u ∘ (A.chart q).symm) y i)=L⁻¹^2):
    let q:=fun y:SpaceModel=>e.symm y
    let J:=fun y=>actualChartJacobian ((A.chart (q y)) ∘ e.symm) y
    let h:=fun y=>(J y).transpose*A.metric (q y) (A.chart (q y) (q y))*J y
    Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 (μ^2 • (1:SpinRealMatrix))) →
    (∀i:Ix3,Tendsto (fun r:ℝ=>r*fderiv ℝ (u∘e.symm) (x r) (endUnitAxis i)) atTop (𝓝 ((endUnitAxis 0) i))) →
    L=μ:=by
  intro q J h gram electric
  have det:Continuous (fun K:SpinRealMatrix=>K.det):=continuous_id.matrix_det
  have far:∀ᶠr:ℝ in atTop,IsUnit ((J (x r)).det):=by
    have lim: Tendsto (fun r:ℝ=>(r^2 • h (x r)).det) atTop (𝓝 (μ^2 • (1:SpinRealMatrix)).det):=
      (det.tendsto _).comp gram
    have hn:(μ^2 • (1:SpinRealMatrix)).det≠0:=by simp [mp.ne']
    filter_upwards [lim.eventually_ne hn] with r t
    apply isUnit_iff_ne_zero.mpr
    intro bad
    apply t
    change (r^2 • ((J (x r)).transpose*A.metric _ _*J (x r))).det=0
    rw [Matrix.det_smul,Matrix.det_mul,bad,mul_zero,mul_zero]
  obtain ⟨R,late⟩:=eventually_atTop.1 (valid.and far)
  let a:=max R 1
  let rad:=fun n:ℕ=>a+(n:ℝ)
  have ap:0<a:=zero_lt_one.trans_le (le_max_right ..)
  have rp(n:ℕ):0<rad n:=add_pos_of_pos_of_nonneg ap (Nat.cast_nonneg _)
  have big(n:ℕ):R≤rad n:=(le_max_left ..).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have rt:Tendsto rad atTop atTop:=by
    apply tendsto_atTop.2
    intro z
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop z] with n hn
    exact hn.trans (le_add_of_nonneg_left ap.le)
  let y:=fun n=>x (rad n)
  let point:=fun n:ℕ=>q (y n)
  let jet:=fun n:ℕ=>rad n • J (y n)
  have jd(n:ℕ):IsUnit (jet n).det:=by
    change IsUnit (rad n • J (y n)).det
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (rp n).ne').pow _).mul (late _ (big n)).2
  have gr(i j:Ix3):Tendsto (fun n:ℕ=>((jet n).transpose*A.metric (point n) (A.chart (point n) (point n))*jet n) i j) atTop (𝓝 ((μ^2 • (1:SpinRealMatrix)) i j)):=by
    have lim:=((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp gram i) j).comp rt)
    apply lim.congr
    intro n
    change (rad n^2 • ((J (y n)).transpose*A.metric (point n) (A.chart (point n) (point n))*J (y n))) i j=
      ((rad n • J (y n)).transpose*A.metric (point n) (A.chart (point n) (point n))*(rad n • J (y n))) i j
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have er(i:Ix3):Tendsto (fun n:ℕ=>(jet n).transpose.mulVec
      (actualRecoveryLogDifferentialAxis (u ∘ (A.chart (point n)).symm) (A.chart (point n) (point n))) i)
      atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i)):=by
    have lim:=(electric i).comp rt
    have ax:(endUnitAxis 0) i=(Pi.single (0:Ix3) (1:ℝ):Tangent) i:=by
      simp [endUnitAxis,Pi.single_apply,eq_comm]
    rw [ax] at lim
    apply lim.congr
    intro n
    let z:=y n
    let w:=point n
    let f:SpaceModel→SpaceModel:=(A.chart w) ∘ e.symm
    let v:=u ∘ (A.chart w).symm
    have hy:z∈e.target:=(late _ (big n)).1
    have ww:w∈(A.chart w).source:=A.memSource w
    have fs:DifferentiableAt ℝ f z:=
      (contMDiffAt_iff_contDiffAt.mp ((((ac w) w ww).contMDiffAt ((A.chart w).open_source.mem_nhds ww)).comp z
        ((ei z hy).contMDiffAt (e.open_target.mem_nhds hy)))).differentiableAt (by simp)
    have vs:DifferentiableAt ℝ v (f z):=
      ((us w).contDiffAt ((A.chart w).open_target.mem_nhds ((A.chart w).map_source ww))).differentiableAt (by simp)
    have near:=((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto.eventually
      ((A.chart w).open_source.mem_nhds ww))
    have eq:(u∘e.symm)=ᶠ[𝓝 z](v∘f):=near.mono (fun t ht=>by
      change u (e.symm t)=u ((A.chart w).symm ((A.chart w) (e.symm t)))
      rw [(A.chart w).left_inv ht])
    have chain:(fderiv ℝ (u∘e.symm) z) (endUnitAxis i)=
      (J z).transpose.mulVec (actualRecoveryLogDifferentialAxis v (f z)) i:=by
      rw [eq.fderiv_eq]
      exact actual_scalarChartPartial_comp f v z i fs vs
    change rad n*((fderiv ℝ (u∘e.symm) z) (endUnitAxis i))=((rad n • J z).transpose.mulVec (actualRecoveryLogDifferentialAxis v (f z))) i
    rw [chain,Matrix.transpose_smul,Matrix.smul_mulVec];rfl
  have measured:=kn_actual_original_unscaled_end_chart_calibrates_the_electric_length_to_inverse_mass_without_changing_the_original_input A u point μ mp jet jd gr er
  have constant(n:ℕ):actualRecoveryElectricNormSquared (A.metric (point n))
      (u ∘ (A.chart (point n)).symm) (A.chart (point n) (point n))=L⁻¹^2:=by
    let w:=point n
    let z:=A.chart w w
    have l:=law w z ((A.chart w).map_source (A.memSource w))
    rw [←kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy]
    simp only [Fin.sum_univ_three] at l
    exact l
  have eq:L⁻¹^2=μ⁻¹^2:=tendsto_nhds_unique (tendsto_const_nhds.congr (fun n=>(constant n).symm)) measured
  have inv:L⁻¹=μ⁻¹:=by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp eq) with yes|no
    · exact yes
    · linarith only [no,inv_pos.mpr lp,inv_pos.mpr mp]
  simpa only [inv_inv] using congrArg (fun z:ℝ=>z⁻¹) inv

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_original_end_chart_and_its_two_measured_tails_identify_the_intrinsic_cone_radius_scale_with_the_true_ADM_mass_without_a_moving_frame_registration
