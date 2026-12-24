import TOD4_S1_ACTUAL_TEMPORAL_REAL_SHORT_CLOCK_PARALLEL_WINDOW_R2
import TOD4_S1_ACTUAL_TEMPORAL_EXP_DISPLACED_ORIGINAL_PHASE
import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_FUTURE_WIDER_PHASE_R2

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Each of the actual short displaced curves has the precise
original derivative and continuous velocity on its genuine
closed interval; no differentiability assertion for H is used. -/
theorem actualS1_native_exp_displaced_parallel_path_and_same_velocity
    (G : Cov2) (O : Set SpaceTimeModel) (E : GeodesicState→SpaceTimeModel)
    (W : Set GeodesicState) (Wo : IsOpen W) (Es : ContDiffOn ℝ 1 E W)
    (Gc : ContinuousOn (chartGamma G) O)
    (r : ℝ) (x v : ℝ→SpaceTimeModel)
    (P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (VX : ∀ t∈Icc (0:ℝ) r,x t∈O)
    (xd : ∀ t∈Icc (0:ℝ) r,HasDerivAt x (v t) t)
    (vc : ContinuousOn v (Icc (0:ℝ) r))
    (pd : ∀ t∈Icc (0:ℝ) r,HasDerivAt P ((-chartGamma G (x t) (v t)).comp (P t)) t)
    (u : SpaceTimeModel) (T : ∀ t∈Icc (0:ℝ) r,(x t,P t u)∈W) :
    let y := fun t=>E (x t,P t u)
    let w := fun t=>(actualS1TemporalExpDisplacedPhase G E ((x t,v t),P t u)).2
    ContinuousOn y (Icc (0:ℝ) r) ∧ ContinuousOn w (Icc (0:ℝ) r) ∧
      ∀ t∈Icc (0:ℝ) r,HasDerivAt y (w t) t := by
  intro y w
  have xC : ContinuousOn x (Icc (0:ℝ) r) := fun t T=>(xd t T).continuousAt.continuousWithinAt
  have PC : ContinuousOn P (Icc (0:ℝ) r) := fun t T=>(pd t T).continuousAt.continuousWithinAt
  have KC : ContinuousOn (fun t=>P t u) (Icc (0:ℝ) r) := PC.clm_apply continuousOn_const
  have A : ContinuousOn (fun t=>(x t,P t u)) (Icc (0:ℝ) r) := xC.prodMk KC
  have D : ContinuousOn (fderiv ℝ E) W :=
    (Es.fderiv_of_isOpen Wo (m:=0) (by norm_num)).continuousOn
  have K : ContinuousOn (fun t=> -chartGamma G (x t) (v t) (P t u)) (Icc (0:ℝ) r) :=
    (((Gc.comp xC VX).clm_apply vc).clm_apply KC).neg
  refine ⟨Es.continuousOn.comp A T,(D.comp A T).clm_apply (vc.prodMk K),?_⟩
  intro t H
  have Q := (ContinuousLinearMap.apply ℝ SpaceTimeModel u).hasFDerivAt.comp_hasDerivAt t (pd t H)
  exact actualS1_exp_displaced_phase_true_arc_derivative G E x (fun s=>P s u) t
    (v t) (xd t H) Q ((Es.contDiffAt (Wo.mem_nhds (T t H))).differentiableAt one_ne_zero)

theorem actualS1_displaced_curve_same_auxiliary_length_grows_at_least_half
    (A : Cov2) (O : Set SpaceTimeModel) (AC : ContinuousOn (chartB A) O)
    (r : ℝ) (r0 : 0≤r) (y w : ℝ→SpaceTimeModel)
    (YC : ContinuousOn y (Icc (0:ℝ) r)) (WC : ContinuousOn w (Icc (0:ℝ) r))
    (X : ∀ t∈Icc (0:ℝ) r,y t∈O)
    (fast : ∀ t∈Icc (0:ℝ) r,1/4<chartB A (y t) (w t) (w t)) :
    r/2≤∫ t in (0:ℝ)..r,Real.sqrt (chartB A (y t) (w t) (w t)) := by
  let f := fun t=>Real.sqrt (chartB A (y t) (w t) (w t))
  have FC : ContinuousOn f (Icc (0:ℝ) r) := Real.continuous_sqrt.comp_continuousOn
    (((AC.comp YC X).clm_apply WC).clm_apply WC)
  have H := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) r0 (intervalIntegrable_const (c:=(1/2:ℝ)))
     (FC.intervalIntegrable_of_Icc r0) (fun t T=>?_ )
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    simpa only [f,div_eq_mul_inv,one_mul] using H
  · change 1/2≤Real.sqrt (chartB A (y t) (w t) (w t))
    have H : Real.sqrt (1/4)=1/2 := by
      calc
        _ = Real.sqrt ((1/2:ℝ)^2) := congrArg Real.sqrt (by norm_num)
        _ = _ := Real.sqrt_sq (by norm_num)
    rw [←H]
    exact Real.sqrt_le_sqrt (fast t T).le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_exp_displaced_parallel_path_and_same_velocity
#print axioms EMClassification.Tod4.actualS1_displaced_curve_same_auxiliary_length_grows_at_least_half