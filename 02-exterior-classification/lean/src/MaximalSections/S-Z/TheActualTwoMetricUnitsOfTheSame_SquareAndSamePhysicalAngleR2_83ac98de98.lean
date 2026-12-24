import C30RTod5TheSamePhysicalUnitGraphNormalKeepsItsLiteralTemporalAngleUnderTheTrueScaledRindlerCoframeR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V₄" => SpaceTimeModel

/-- The actual inverse square of the physical regular time is the square
of the true positive clock change times the inverse square in the zoomed
room. In particular the uniform lower price on a physical ratio window
becomes exactly the radius weighted lower price in the signed room. -/
theorem c30rTod5_the_same_measured_affine_time_covector_pays_its_exact_dual_square_when_read_in_the_true_regular_metric_units
    (G B:Cov2)(φ t:V₄→ℝ)(z p:V₄)
    (I:V₄≃L[ℝ]V₄)(c:ℝ)(cp:0<c)
    (gD:IsUnit (G z).det)(bD:IsUnit (B p).det)(sy:(B p).transpose=B p)
    (gQ:0<graphActualClockSquare G φ z)(bQ:0<graphActualClockSquare B t p)
    (gB:∀a b,chartB G z a b=chartB B p (I a) (I b))
    (cl:∀a,fderiv ℝ t p (I a)=c*fderiv ℝ φ z a):
    graphActualClockSquare B t p=c^2*graphActualClockSquare G φ z ∧
    ∀n:V₄,-chartB G z n (graphActualTemporalObserver G φ z)=
      -chartB B p (I n) (graphActualTemporalObserver B t p):=by
  let R:=graphActualClockSquare G φ z
  let S:=graphActualClockSquare B t p
  let U:=graphActualTemporalObserver G φ z
  let V:=graphActualTemporalObserver B t p
  let a:=R^(-(1/2):ℝ)
  let b:=S^(-(1/2):ℝ)
  have ap:0<a:=Real.rpow_pos_of_pos gQ _
  have bp:0<b:=Real.rpow_pos_of_pos bQ _
  have vu:chartB B p V V= -1:=actualGraph_temporalObserver_unit B t p bD bQ
  have uu:chartB G z U U= -1:=actualGraph_temporalObserver_unit G φ z gD gQ
  let d:=b*c/a
  have pos:0<d:=div_pos (mul_pos bp cp) ap
  have same(n:V₄):-chartB G z n U= -chartB B p (I n) V:=
    c30rTod5_one_normal_uses_its_literal_same_temporal_angle_in_both_physical_metric_units
      G B φ t z p n I c cp gD bD sy gQ bQ gB cl
  have scale(n:V₄):chartB B p (I n) V=d*chartB G z n U:=by
    rw [show V=graphActualTemporalObserver B t p from rfl,
      show U=graphActualTemporalObserver G φ z from rfl,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock B t p (I n) bD,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock G φ z n gD,cl]
    change -b*(c*fderiv ℝ φ z n)=d*(-a*fderiv ℝ φ z n)
    dsimp only [d]
    field_simp [ap.ne'] <;> ring
  have back:d=1:=by
    have s1:=same U
    have s2:=scale U
    rw [uu] at s1 s2
    linarith only [s1,s2]
  have bc:b*c=a:=((div_eq_iff ap.ne').mp (show b*c/a=1 from back)).trans (one_mul a)
  have aS:a*Real.sqrt R=1:=by
    dsimp only [a]
    rw [Real.sqrt_eq_rpow,←Real.rpow_add gQ]
    norm_num
  have bS:b*Real.sqrt S=1:=by
    dsimp only [b]
    rw [Real.sqrt_eq_rpow,←Real.rpow_add bQ]
    norm_num
  have sqrt:Real.sqrt S=c*Real.sqrt R:=by
    apply (mul_left_cancel₀ bp.ne')
    rw [bS,←mul_assoc,bc,aS]
  refine ⟨?_,same⟩
  change S=c^2*R
  have sp:0≤S:=bQ.le
  have rp:0≤R:=gQ.le
  calc
    S=(Real.sqrt S)^2:=(Real.sq_sqrt sp).symm
    _=c^2*R:=by rw [sqrt,mul_pow,Real.sq_sqrt rp]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_measured_affine_time_covector_pays_its_exact_dual_square_when_read_in_the_true_regular_metric_units
