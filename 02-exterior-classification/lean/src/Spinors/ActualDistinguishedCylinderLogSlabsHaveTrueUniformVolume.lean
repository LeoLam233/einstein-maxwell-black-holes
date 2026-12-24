import integration_tod3.SpinActualOuterUniformMetricVolume
import integration_tod3.RestNewtonActualRadialMoments
import integration_tod3.RecoveryActualOuterChordEstimate

/-! The unit-log annuli on the original distinguished cylindrical
end have uniform *physical* volume. Only the same metric density or
the same spherical limit is used; the ambient coordinate volume of
a raw radial annulus grows cubically and cannot just be bounded. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Metric Matrix Tod4 RestHarmonic SpinClifford SwitchedFlux
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem actual_recovery_uniform_upper_cylindrical_density_from_original_scaled_metric
    (h : SpatialCov2)
    (sc : ∀x:ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 1)) :
    ∃ R:ℝ,∀ y:SpaceModel,R≤‖y‖→‖y‖^3*actualHorizontalChartDensity h y≤2 := by
  apply actual_outer_uniform_exterior_from_all_true_moving_spheres _ ?_ (endUnitAxis 0) (EMClassification.Tod3.Recovery.actual_recovery_end_axis_norm 0)
  intro x rad
  have G := sc x rad
  let d := fun r:ℝ=>Real.sqrt ((r^2 • h (x r)).det)
  have D : Tendsto d atTop (𝓝 1) := by
    have v : Continuous (fun T:SpinRealMatrix=>T.det) := continuous_id.matrix_det
    have j := Real.continuous_sqrt.continuousAt.tendsto.comp (v.continuousAt.tendsto.comp G)
    change Tendsto d atTop (𝓝 (Real.sqrt ((1:SpinRealMatrix).det))) at j
    simpa only [Matrix.det_one,Real.sqrt_one] using j
  have L := D.eventually_le_const (by norm_num : (1:ℝ)<2)
  filter_upwards [rad,eventually_gt_atTop (0:ℝ),L] with r rr rp v
  rw [rr]
  have m : (r^2 • h (x r)).det=(r^3)^2*(h (x r)).det := by rw [Matrix.det_smul,Fintype.card_fin];ring
  change Real.sqrt ((r^2 • h (x r)).det)≤2 at v
  rw [m,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r^3)] at v
  exact v

variable {B:Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]

theorem actual_same_outer_log_annulus_metric_volume_uniform
    (A:ActualSpatialMetricAtlas B) (p:B) (R C : ℝ) (C0:0≤C)
    (endC : ∀z:SpaceModel,R≤‖z‖→z∈(A.chart p).target)
    (density : ∀z:SpaceModel,R≤‖z‖→‖z‖^3*actualHorizontalChartDensity (A.metric p) z ≤ C) :
    ∃K:ℝ,0≤K ∧ ∀s:ℝ,R≤Real.exp s→
      A.volume ((A.chart p).symm '' {z:SpaceModel|Real.exp s≤‖z‖ ∧ ‖z‖≤Real.exp (s+1)})≤ENNReal.ofReal K := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  let l := Real.exp 1+1
  have l0 : 0<l := by unfold l; positivity
  let K := (4/3*Real.pi)*l^3*C
  have K0 : 0≤K := by unfold K;positivity
  refine ⟨K,K0,?_⟩
  intro s rs
  let r := Real.exp s
  let f := A.chart p
  let U : Set SpaceModel := {z|r≤‖z‖ ∧ ‖z‖≤Real.exp (s+1)}
  let G := f.symm '' U
  let b := ball (0:SpaceModel) (l*r)
  have r0 : 0<r := Real.exp_pos _
  have ltq : Real.exp (s+1)<l*r := by
    rw [Real.exp_add]
    change r*Real.exp 1<(Real.exp 1+1)*r
    nlinarith only [r0]
  have t : U⊆f.target := fun _ hz=>endC _ (rs.trans hz.1)
  have uc : IsCompact U := by
    have Ue : U=closedBall (0:SpaceModel) (Real.exp (s+1)) ∩ {z|r≤‖z‖} := by
      ext z
      simp only [U,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right,and_comm]
    rw [Ue]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have gc : IsCompact G := uc.image_of_continuousOn (f.symm.continuousOn.mono t)
  have sub : G⊆f.source := by rintro _ ⟨y,hy,rfl⟩;exact f.map_target (t hy)
  have im : f '' G=U := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rwa [f.right_inv (t hw)]
    · intro hz
      exact ⟨f.symm z,⟨z,hz,rfl⟩,f.right_inv (t hz)⟩
  have Q := A.volume_chart_integral p gc.measurableSet sub (fun _=>1) measurable_const
  change (∫ x in G,(1:ℝ) ∂A.volume)=∫ z in f '' G,actualHorizontalChartDensity (A.metric p) z*1 at Q
  simp only [im,mul_one,setIntegral_const,smul_eq_mul] at Q
  have du : IntegrableOn (actualHorizontalChartDensity (A.metric p)) U :=
    ((A.chartDensity_continuousOn p).mono t).integrableOn_compact uc
  have k0 : 0≤C/r^3 := by positivity
  have ub : U⊆b := fun z hz=>mem_ball_zero_iff.mpr (hz.2.trans_lt ltq)
  have ic : IntegrableOn (fun _:SpaceModel=>C/r^3) U volume := integrableOn_const uc.measure_lt_top.ne
  have bound := setIntegral_mono_on du ic uc.measurableSet
    (fun z hz=>by
      apply (le_div_iff₀ (pow_pos r0 3)).mpr
      have nn : 0≤actualHorizontalChartDensity (A.metric p) z := Real.sqrt_nonneg _
      have lo : r^3≤‖z‖^3 := pow_le_pow_left₀ r0.le hz.1 _
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right lo nn).trans (density z (rs.trans hz.1)))
  have vB : (volume:Measure SpaceModel).real b=(4/3*Real.pi)*(l*r)^3 := by
    simp only [b,Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg l0.le r0.le),ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
    ring
  have vbfin : (volume:Measure SpaceModel) b≠(⊤:ℝ≥0∞) := ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:SpaceModel) (l*r)).measure_lt_top)).ne
  have mono : (volume:Measure SpaceModel).real U≤volume.real b :=
    ENNReal.toReal_mono vbfin (measure_mono ub)
  have res : A.volume.real G≤K := by
    rw [Q]
    refine bound.trans ?_
    rw [setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right mono k0).trans_eq ?_
    rw [vB]
    unfold K
    field_simp
  exact (ENNReal.toReal_le_toReal gc.measure_lt_top.ne ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal K0])

#print axioms actual_recovery_uniform_upper_cylindrical_density_from_original_scaled_metric
#print axioms actual_same_outer_log_annulus_metric_volume_uniform
end
end EMClassification.Tod3.SpinEnd