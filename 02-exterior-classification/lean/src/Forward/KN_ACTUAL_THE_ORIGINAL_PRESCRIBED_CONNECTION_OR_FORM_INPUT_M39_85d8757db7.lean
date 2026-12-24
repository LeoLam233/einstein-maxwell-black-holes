import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric

/-! w_sp=-D X-flat in the actual rotating chart. Neither w nor its
connection nor its spatial reads are free input; the original g and
old Ernst field determine them. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀v∈Ω,0<1+g v 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let h:=restMassPhysicalSpatialBlock G x
    let X:=actualRecoveryTrueProductShift G x
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
      MetricConnectionAt G x ∧ (G x).det<0 ∧ (G x).transpose=G x ∧ w x 0=1-D x ∧
        ∀i:Ix3,w x i.succ= -(D x)*endMatrixPair h X (endUnitAxis i) := by
  intro U D w G h X pos
  obtain ⟨_,l,c⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy:(G x).transpose=G x:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm (Real.pi/2) x
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  have dn:D x≠0:=by change Complex.normSq (chiAngle (U x) (Real.pi/2))≠0;rw [KNConverse.kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr un).ne'
  refine ⟨c x hx,l x hx,sy,rfl,?_⟩
  intro i
  have A:=actual_recovery_prescribed_physical_gauge_reads_the_mixed_native_rank_metric g D x dn (safe x hx).ne' i
  have B:=actual_recovery_same_registered_metric_shift_dual G x (c x hx) (l x hx) sy pos (endUnitAxis i)
  have lift:restSpatialToSpaceTime (endUnitAxis i)=eAxis i.succ:=by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j=>?_) k
    · change (0:ℝ)=(if (0:Ix4)=i.succ then 1 else 0)
      simp [Ne.symm (Fin.succ_ne_zero i)]
    · change (if i=j then (1:ℝ) else 0)=(if j.succ=i.succ then 1 else 0)
      simp only [Fin.succ_inj,eq_comm]
  rw [lift,chartB_axes] at B
  change w x i.succ= -(D x)*G x 0 i.succ at A
  exact A.trans (congrArg (fun t:ℝ=> -(D x)*t) B)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart
