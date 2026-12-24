import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
import integration_tod3.StationaryActualMovedKillingRead
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem kn_actual_the_actual_rank_pulled_Killing_and_primitive_spatial_rows_equal_minus_the_same_positive_weight_times_the_true_prescribed_curvature_defect_from_only_the_two_physical_scalar_jet_identities
    (Y w:SpaceTimeModel→V4) (f D k:SpaceTimeModel→ℝ) (Θ:Cov2) (x:SpaceTimeModel)
    (d:D x≠0) (kd:DifferentiableAt ℝ k x) (dd:DifferentiableAt ℝ D x)
    (fd:DifferentiableAt ℝ f x) (wd:∀i:Ix3,DifferentiableAt ℝ (fun z=>w z i.succ) x)
    (mass:(fun z=>k z*D z)=ᶠ[𝓝 x](fun z=>1-f z))
    (sp:∀i:Ix3,(fun z=>k z*w z i.succ)=ᶠ[𝓝 x](fun z=> -Y z i.succ))
    (Ytime:∀i,realExteriorChart Y x 0 i=chartPartial f x i)
    (Ttime:∀i,Θ x 0 i=chartPartial D x i) (sk:∀i j,Θ x i j= -Θ x j i)
    (i j:Ix3):
    let C:=realExteriorChart Y x+k x • Θ x
    let A:=actualRankA stationTime (w x) (D x)
    (A.transpose*C*A) i.succ j.succ=k x*(Θ x i.succ j.succ-realExteriorChart w x i.succ j.succ):=by
  intro C A
  have dk(a:Ix4):chartPartial k x a*D x+k x*chartPartial D x a= -chartPartial f x a:=by
    have h:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis a)) mass.fderiv_eq
    change chartPartial (fun z=>k z*D z) x a=chartPartial (fun z=>1-f z) x a at h
    rw [actual_written_partial_mul k D x a kd dd,actual_partial_sub (fun _=>1) f x a (differentiableAt_const _) fd] at h
    simpa [chartPartial] using h
  have dw(a:Ix4) (b:Ix3):chartPartial (fun z=>Y z b.succ) x a=
      -(chartPartial k x a*w x b.succ+k x*chartPartial (fun z=>w z b.succ) x a):=by
    have h:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis a)) (sp b).fderiv_eq
    change chartPartial (fun z=>k z*w z b.succ) x a=chartPartial (fun z=> -Y z b.succ) x a at h
    rw [actual_written_partial_mul k (fun z=>w z b.succ) x a kd (wd b)] at h
    have neg:chartPartial (fun z=> -Y z b.succ) x a= -chartPartial (fun z=>Y z b.succ) x a:=by
      change (fderiv ℝ (-(fun z:SpaceTimeModel=>Y z b.succ)) x) (eAxis a)= -((fderiv ℝ (fun z:SpaceTimeModel=>Y z b.succ) x) (eAxis a))
      simp only [fderiv_neg,_root_.neg_apply]
    rw [neg] at h;linarith
  have yy(a b:Ix4):realExteriorChart Y x a b= -realExteriorChart Y x b a:=by unfold realExteriorChart;ring
  have cs(a b:Ix4):C a b= -C b a:=by
    change realExteriorChart Y x a b+k x*Θ x a b= -(realExteriorChart Y x b a+k x*Θ x b a)
    rw [yy a b,sk a b];ring
  have ct(a:Ix4):C 0 a= -(chartPartial k x a*D x):=by
    change realExteriorChart Y x 0 a+k x*Θ x 0 a=_
    rw [Ytime,Ttime];linarith only [dk a]
  have cz:C 0 0=0:=by linarith only [cs 0 0]
  have slots:=kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows C (w x) (D x) i.succ j.succ
  change D x*((A.transpose*C*A) i.succ j.succ)=D x*(C i.succ j.succ+(w x i.succ/D x)*C 0 j.succ+(C i.succ 0+(w x i.succ/D x)*C 0 0)*(w x j.succ/D x)) at slots
  rw [mul_left_cancel₀ d slots,cz,cs i.succ 0,ct i.succ,ct j.succ]
  change (realExteriorChart Y x i.succ j.succ+k x*Θ x i.succ j.succ)+_+_ = _
  unfold realExteriorChart
  rw [dw i.succ j,dw j.succ i]
  field_simp [d]; ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_actual_rank_pulled_Killing_and_primitive_spatial_rows_equal_minus_the_same_positive_weight_times_the_true_prescribed_curvature_defect_from_only_the_two_physical_scalar_jet_identities
