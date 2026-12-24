import integration_tod3.RecoveryActualTheGenuineStaticGaugeMeasuresItsThreePhysicalCurvatureRowsBeforeAnyPrimitiveExists
import integration_tod3.StationaryActualGenericChartMetric

namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

private theorem actual_static_metric_finite_sum_smooth (Ω:Set SpaceTimeModel) (I:Finset Ix4)
    (f:Ix4→SpaceTimeModel→ℝ) (hf:∀i∈I,ContDiffOn ℝ ∞ (f i) Ω) : ContDiffOn ℝ ∞ (fun x=>∑i∈I,f i x) Ω:=by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

theorem actual_recovery_smooth_native_stationary_rank_metric_is_obtained_from_the_individual_old_slots
    (g:Cov2) (w:SpaceTimeModel→V4) (δ:SpaceTimeModel→ℝ) (Ω:Set SpaceTimeModel)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun p=>g p i j) Ω) (ws:∀i,ContDiffOn ℝ ∞ (fun p=>w p i) Ω)
    (ds:ContDiffOn ℝ ∞ δ Ω) (dn:∀p∈Ω,δ p≠0) (i j:Ix4) :
    ContDiffOn ℝ ∞ (fun x=>actualRankMetric (g x) stationTime (w x) (δ x) i j) Ω := by
  let A:=fun x=>actualRankA stationTime (w x) (δ x)
  have s (a b:Ix4):ContDiffOn ℝ ∞ (fun x=>A x a b) Ω:=by
    change ContDiffOn ℝ ∞ (fun x=>(1:FourMatrix) a b+rankTerm stationTime (fun k=>w x k/δ x) a b) Ω
    simp_rw [rankTerm_slot]
    exact contDiffOn_const.add (contDiffOn_const.mul ((ws b).div ds dn))
  change ContDiffOn ℝ ∞ (fun x=>δ x*((A x).transpose*g x*A x) i j) Ω
  apply ds.mul
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply actual_static_metric_finite_sum_smooth
  intro a _
  apply ContDiffOn.mul _ (s a j)
  apply actual_static_metric_finite_sum_smooth
  intro b _
  exact (s b i).mul (gs b a)

theorem actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀a∈Ω,0<1+g a 0 0) :
    let U:=originalU Er
    let t:=Real.pi/2
    let δ:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g δ
    let G:=registeredAngleMetric g U (fun _=>w) t
    (∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) Ω) ∧ (∀y∈Ω,(G y).det<0) ∧ ∀y∈Ω,MetricConnectionAt G y := by
  intro U t δ w G
  have dd:δ=(fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
  have ds:ContDiffOn ℝ ∞ δ Ω:=by
    rw [dd];intro y hy
    exact (actual_registered_theta_smooth U B 0 y ∞ (((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy))
      (fun a b=>(P.ernst.Hsmooth a b y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)) 0 0).2.contDiffWithinAt
  have dn (x:SpaceTimeModel) (hx:x∈Ω):δ x≠0:=by
    change Complex.normSq (chiAngle (U x) (Real.pi/2))≠0
    rw [kn_sZero_actual_angle_uses_U]
    exact (Complex.normSq_pos.mpr (actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P x hx (safe x hx))).ne'
  have ws:=actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots g δ Ω ds (P.gSmooth 0) (fun a ha=>(safe a ha).ne')
  have sm:∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) Ω:=actual_recovery_smooth_native_stationary_rank_metric_is_obtained_from_the_individual_old_slots g w δ Ω P.gSmooth ws ds dn
  have neg (x:SpaceTimeModel) (hx:x∈Ω):(G x).det<0:=by
    have time:(∑j:Ix4,stationTime j*w x j)=1-δ x:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
    change (actualRankMetric (g x) stationTime (w x) (δ x)).det<0
    rw [actual_rank_metric_det _ _ _ _ (dn x hx) time]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (dn x hx)) (P.gNeg x hx)
  refine ⟨sm,neg,actual_genericChartMetricConnectionAt G Ω P.ernst.isOpen sm ?_ (fun x hx=>(neg x hx).ne)⟩
  intro x i j
  exact congrArg (fun A:FourMatrix=>A j i) (actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t x)

#print axioms actual_recovery_smooth_native_stationary_rank_metric_is_obtained_from_the_individual_old_slots
#print axioms actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart
end
end EMClassification.Tod3.Recovery
