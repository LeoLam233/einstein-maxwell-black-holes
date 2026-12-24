import TOD2_CORNER_GNC_ACTUAL_FLAT_PERIODIC_MINUS_SAME_TIME_ZERO_R3
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_ALL_FDERIV_R5

/-! The true period mean, with t=P*s so that s in [0,1] is the
original time of integration divided by the period. This reuses the
already checked compact-parameter differentiation of the real radial
construction. -/
namespace EMClassification.WedgeEdge
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
noncomputable section
set_option autoImplicit false

def gncActualNormalizedTimeAverage (P:ℝ) (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  ∫ s in (0:ℝ)..1,f (x+(P*s) • eAxis 0)

theorem gnc_actual_time_mean_normalized_integrand_is_joint_smooth
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (T:∀x∈O,∀ t:ℝ,x+t • eAxis 0∈O) (P:ℝ)
    (x:SpaceTimeModel) (X:x∈O) (s:ℝ) :
    ContDiffAt ℝ ∞ (fun w:SpaceTimeModel×ℝ=>f (w.1+(P*w.2) • eAxis 0)) (x,s) := by
  have D : ContDiff ℝ ∞ (fun w:SpaceTimeModel×ℝ=>w.1+(P*w.2) • eAxis 0) := by fun_prop
  exact (F.contDiffAt (o.mem_nhds (T x X (P*s)))).comp
    (f:=fun w:SpaceTimeModel×ℝ=>w.1+(P*w.2) • eAxis 0) (x,s) D.contDiffAt

theorem gnc_actual_time_mean_normalized_is_smooth
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (T:∀x∈O,∀ t:ℝ,x+t • eAxis 0∈O) (P:ℝ) :
    ContDiffOn ℝ ∞ (gncActualNormalizedTimeAverage P f) O :=
  gnc_actual_smooth_parameter_integral_on_open _ O o
    (fun x X s _=>gnc_actual_time_mean_normalized_integrand_is_joint_smooth O o f F T P x X s)

theorem gnc_actual_time_mean_normalized_reads_partial
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (T:∀x∈O,∀ t:ℝ,x+t • eAxis 0∈O) (P:ℝ)
    (x:SpaceTimeModel) (X:x∈O) (i:Ix4) :
    chartPartial (gncActualNormalizedTimeAverage P f) x i=
      gncActualNormalizedTimeAverage P (fun z=>chartPartial f z i) x := by
  let K:=fun w:SpaceTimeModel×ℝ=>f (w.1+(P*w.2) • eAxis 0)
  let D:=gncActualParametricLeftFDeriv K
  have KS (y:SpaceTimeModel) (Y:y∈O) (s:ℝ) :
      ContDiffAt ℝ ∞ K (y,s) :=
    gnc_actual_time_mean_normalized_integrand_is_joint_smooth O o f F T P y Y s
  have H := (gnc_actual_smooth_parameter_integral_first_fderiv K O o (fun y Y s _=>KS y Y s) x X).fderiv
  let L : (SpaceTimeModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis i)
  have DC : ContinuousOn (fun s:ℝ=>D (x,s)) (Icc (0:ℝ) 1) :=
    gnc_actual_joint_smooth_parameter_slice_continuousOn D x
      (fun s _=>gnc_actual_joint_smooth_left_FDeriv K _ (KS x X s))
  have DI : IntervalIntegrable (fun s:ℝ=>D (x,s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
  have read (s:ℝ) : D (x,s)=fderiv ℝ f (x+(P*s) • eAxis 0) := by
    have Q := gnc_actual_joint_smooth_left_slice_hasFDerivAt K x s (KS x X s)
    have dF := ((F.contDiffAt (o.mem_nhds (T x X (P*s)))).differentiableAt (by simp)).hasFDerivAt
    have E := dF.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).add_const ((P*s) • eAxis 0))
    rw [ContinuousLinearMap.comp_id] at E
    exact Q.unique E
  unfold chartPartial
  change L (fderiv ℝ (fun y=>∫ s in (0:ℝ)..1,K (y,s)) x)=_
  rw [H]
  rw [←L.intervalIntegral_comp_comm DI]
  unfold gncActualNormalizedTimeAverage
  apply intervalIntegral.integral_congr
  intro s _
  exact congrArg (fun B:SpaceTimeModel→L[ℝ]ℝ=>B (eAxis i)) (read s)

theorem gnc_actual_time_mean_normalized_reads_all_radial_words
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (T:∀x∈O,∀ t:ℝ,x+t • eAxis 0∈O) (P:ℝ) (n:ℕ) :
    EqOn (gncActualRealRadialWord n (gncActualNormalizedTimeAverage P f))
      (gncActualNormalizedTimeAverage P (gncActualRealRadialWord n f)) O := by
  induction n with
  | zero => exact fun _ _=>rfl
  | succ n IH =>
      intro x X
      have E : gncActualRealRadialWord n (gncActualNormalizedTimeAverage P f)=ᶠ[𝓝 x]
        gncActualNormalizedTimeAverage P (gncActualRealRadialWord n f) :=
        (o.eventually_mem X).mono IH
      change chartPartial (gncActualRealRadialWord n (gncActualNormalizedTimeAverage P f)) x 1=
        gncActualNormalizedTimeAverage P (fun z=>chartPartial (gncActualRealRadialWord n f) z 1) x
      have H : chartPartial (gncActualRealRadialWord n (gncActualNormalizedTimeAverage P f)) x 1=
        chartPartial (gncActualNormalizedTimeAverage P (gncActualRealRadialWord n f)) x 1 := by
        unfold chartPartial
        rw [E.fderiv_eq]
      exact H.trans (gnc_actual_time_mean_normalized_reads_partial O o _
        (gnc_actual_radial_word_smoothOn f O o F n) T P x X 1)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_mean_normalized_is_smooth
#print axioms EMClassification.WedgeEdge.gnc_actual_time_mean_normalized_reads_partial
#print axioms EMClassification.WedgeEdge.gnc_actual_time_mean_normalized_reads_all_radial_words
