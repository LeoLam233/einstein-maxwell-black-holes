import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_AUXILIARY_UNIT_STATES
import TOD4_S1_ACTUAL_TEMPORAL_TRUE_PARALLEL_RADIAL_MEASURE_R2
import Mathlib.Analysis.Calculus.BumpFunction.Basic

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace EMClassification.Tod4
noncomputable section

/-- Compactness of the same auxiliary unit tangent bundle yields
a uniform comparison to the coordinate norm, without choosing
a separately smooth square root of the positive matrix. -/
theorem actualS1_auxiliary_physical_metric_compact_uniform_coercive
    (G : Cov2) (O K : Set SpaceTimeModel) (Kc : IsCompact K) (KO : K⊆O)
    (B : ContinuousOn (chartB G) O)
    (pos : ∀ x∈O,∀ u≠(0:SpaceTimeModel),0<chartB G x u u) :
    ∃ κ>0,∀ x∈K,∀ v : SpaceTimeModel,κ*‖v‖^2≤chartB G x v v := by
  let S := sphere (0:SpaceTimeModel) 1
  let R := K×ˢS
  let f := fun z : GeodesicState=>chartB G z.1 z.2 z.2
  have Rc : IsCompact R := Kc.prod (isCompact_sphere _ _)
  have Fc : ContinuousOn f R := ((B.comp continuous_fst.continuousOn
    (fun _ Z=>KO Z.1)).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have fpos (z : GeodesicState) (Z : z∈R) : 0<f z := by
    have N : ‖z.2‖=1 := by simpa only [S,mem_sphere,dist_zero_right] using Z.2
    exact pos z.1 (KO Z.1) z.2 (fun E=>by rw [E,norm_zero] at N; exact zero_ne_one N)
  have V0 (v : SpaceTimeModel) (V : v≠0) : ‖v‖⁻¹ • v∈S := by
    have n0 := norm_pos_iff.mpr V
    change dist (‖v‖⁻¹ • v) 0=1
    simp only [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n0.le)]
    exact inv_mul_cancel₀ n0.ne'
  by_cases Rn : R.Nonempty
  · obtain ⟨q,Q,minq⟩ := Rc.exists_isMinOn Rn Fc
    refine ⟨f q,fpos q Q,?_⟩
    intro x X v
    by_cases V : v=0
    · simp [V]
    · have n0 := norm_pos_iff.mpr V
      let u := ‖v‖⁻¹ • v
      have E : ‖v‖ • u=v := smul_inv_smul₀ n0.ne' _
      have Lg : f q≤f (x,u) := minq ⟨X,V0 v V⟩
      calc
        _ ≤ f (x,u)*‖v‖^2 := mul_le_mul_of_nonneg_right Lg (sq_nonneg _)
        _ = chartB G x v v := by
          conv_rhs => rw [←E]
          simp only [f,map_smul,_root_.smul_apply,smul_eq_mul]
          ring
  · refine ⟨1,zero_lt_one,?_⟩
    intro x X v
    by_cases V : v=0
    · simp [V]
    · exact (Rn ⟨(x,‖v‖⁻¹ • v),X,V0 v V⟩).elim

theorem actualS1_native_density_positive_mass_from_same_nonnegative_compact_bump
    (b : SpaceTimeModel→ℝ) (B : Continuous b) (K : HasCompactSupport b)
    (B0 : ∀ x,0≤b x) (p : SpaceTimeModel) (P : 0<b p) :
    Integrable b volume ∧ 0<∫ x,b x := by
  have I : Integrable b volume := B.integrable_of_hasCompactSupport K
  refine ⟨I,?_⟩
  let c := b p/2
  have c0 : 0<c := half_pos P
  have N : {x : SpaceTimeModel|c<b x}∈𝓝 p :=
    B.continuousAt.eventually (Ioi_mem_nhds (half_lt_self P))
  obtain ⟨r,r0,R⟩ := Metric.mem_nhds_iff.mp N
  let U := ball p r
  have Um : MeasurableSet U := measurableSet_ball
  have Mf : (volume : Measure SpaceTimeModel) U<(⊤:ℝ≥0∞) :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure SpaceTimeModel).restrict U) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have H : IntegrableOn (fun _ : SpaceTimeModel=>c) U volume := integrable_const _
  have I' : Integrable (U.indicator (fun _ : SpaceTimeModel=>c)) volume :=
    (integrable_indicator_iff Um).mpr H
  have A : ∀ x,U.indicator (fun _ : SpaceTimeModel=>c) x≤b x := by
    intro x
    by_cases X : x∈U
    · rw [indicator_of_mem X]; exact (R X).le
    · rw [indicator_of_notMem X]; exact B0 x
  have J := integral_mono I' I A
  rw [integral_indicator Um,integral_const,MeasureTheory.measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at J
  have pU : 0<(volume : Measure SpaceTimeModel).real U :=
    ENNReal.toReal_pos (measure_ball_pos volume p r0).ne' Mf.ne
  exact (mul_pos pU c0).trans_le J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_physical_metric_compact_uniform_coercive
#print axioms EMClassification.Tod4.actualS1_native_density_positive_mass_from_same_nonnegative_compact_bump