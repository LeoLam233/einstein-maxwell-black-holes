import C30RLead14FutureClockOrientationR3
import C30RLead14WrittenConnectionR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- Changing the positive metric unit and the spacetime chart together
does not change the measured angle. The real isometry of the two
written physical frames includes the metric scale; the two actual
time covectors may differ by a strictly positive clock factor. -/
theorem c30rTod5_one_normal_uses_its_literal_same_temporal_angle_in_both_physical_metric_units
    (G B:Cov2)(φ t:SpaceTimeModel→ℝ)(z p n:SpaceTimeModel)
    (E:SpaceTimeModel≃L[ℝ]SpaceTimeModel)(c:ℝ)(cp:0<c)
    (gD:IsUnit (G z).det)(bD:IsUnit (B p).det)
    (bSym:(B p).transpose=B p)
    (gQ:0<graphActualClockSquare G φ z)(bQ:0<graphActualClockSquare B t p)
    (gB:∀a b,chartB G z a b=chartB B p (E a) (E b))
    (cl:∀a,fderiv ℝ t p (E a)=c*fderiv ℝ φ z a):
    -chartB G z n (graphActualTemporalObserver G φ z)=
      -chartB B p (E n) (graphActualTemporalObserver B t p):=by
  let V:=graphActualTemporalObserver G φ z
  let W:=graphActualTemporalObserver B t p
  let a:=(graphActualClockSquare G φ z)^(-(1/2):ℝ)
  let b:=(graphActualClockSquare B t p)^(-(1/2):ℝ)
  let d:=b*c/a
  have ap:0<a:=Real.rpow_pos_of_pos gQ _
  have bp:0<b:=Real.rpow_pos_of_pos bQ _
  have dp:0<d:=div_pos (mul_pos bp cp) ap
  have Vn:chartB G z V V= -1:=actualGraph_temporalObserver_unit G φ z gD gQ
  have Wn:chartB B p W W= -1:=actualGraph_temporalObserver_unit B t p bD bQ
  have sym(u v:SpaceTimeModel):chartB B p u v=chartB B p v u:=
    c30rLead14_written_symm_of_same_matrix B p u v
      (fun i j=>(congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) bSym).symm)
  have h(u:SpaceTimeModel):chartB B p (E u) W=d*chartB G z u V:=by
    rw [show W=graphActualTemporalObserver B t p from rfl,
      show V=graphActualTemporalObserver G φ z from rfl,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock B t p (E u) bD,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock G φ z u gD,cl]
    change -b*(c*fderiv ℝ φ z u)=d*(-a*fderiv ℝ φ z u)
    dsimp only [d]
    field_simp [ap.ne'] <;> ring
  have x:chartB B p (E V) W= -d:=by rw [h,Vn,mul_neg,mul_one]
  have y:chartB B p W W=d*chartB B p W (E V):=by
    have v:=h (E.symm W)
    rw [gB, E.apply_symm_apply] at v
    exact v
  rw [Wn,sym W (E V),x] at y
  have one:d=1:=by nlinarith only [y,dp,mul_self_nonneg (d-1)]
  change -chartB G z n V= -chartB B p (E n) W
  rw [h,one,one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_normal_uses_its_literal_same_temporal_angle_in_both_physical_metric_units
