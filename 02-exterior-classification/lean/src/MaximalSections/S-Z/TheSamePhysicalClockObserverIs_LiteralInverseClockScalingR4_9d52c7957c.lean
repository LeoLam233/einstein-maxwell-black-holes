import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3
import C30RTod5TheSameTrueBoundedGraphAngleControlsItsOrdinaryRegularSpatialColumnsWithoutAssumingTheyAreOrthogonalToTheOldObserverR3
import C30RLead14WrittenConnectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- The same old normalized time observer has bounded pairings in
all four regular signed columns. Its true r-times covector combines
with the lower bound for r² times its own dual square; no independent
Euclidean bound on a newly chosen lapse observer enters. -/
theorem c30rTod5_the_same_real_finite_time_observer_has_uniform_pairings_on_all_four_regular_columns_from_the_actual_inverse_clock_scale
    (G:Cov2)(κ ρ h H m:ℝ)(kp:0<κ)(rp:0<ρ)(mp:0<m)(hB:|h|≤H)(y:Ω):
    let C:=c30rTod5CanonicalTravelSlots
    let p:=C.symm (c30rTod5NativeFiniteRindlerPoint ρ (κ*h) y)
    let t:=c30rTod5ActualRegularFiniteTime κ
    let Q:=graphActualClockSquare G t p
    let V:=graphActualTemporalObserver G t p
    IsUnit (G p).det → (G p).transpose=G p → m≤ρ^2*Q →
      ∀ i:Ix4,|chartB G p V (eAxis i)|≤(2*Real.exp (κ*H)/κ)/Real.sqrt m:=by
  intro C p t Q V gd gs low i
  have Qp:0<Q:=by
    by_contra! q
    have n:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) q
    linarith only [n,mp,low]
  have sq:Real.sqrt m≤ρ*Real.sqrt Q:=by
    have g:(Real.sqrt m)^2≤(ρ*Real.sqrt Q)^2:=by
      rw [Real.sq_sqrt mp.le,mul_pow,Real.sq_sqrt Qp.le]
      exact low
    simpa only [abs_of_nonneg (Real.sqrt_nonneg m),abs_of_nonneg (mul_nonneg rp.le (Real.sqrt_nonneg Q))] using sq_le_sq.mp g
  let z: E := h • eAxis 0+eAxis 1
  have z0:axisRead 0 z=h:=by simp [z,axisRead,eAxis]
  have z1:axisRead 1 z=1:=by simp [z,axisRead,eAxis]
  have z2:axisRead 2 z=0:=by simp [z,axisRead,eAxis]
  have z3:axisRead 3 z=0:=by simp [z,axisRead,eAxis]
  have pe:c30rTod5ActualRegularPositiveFiniteZoom κ ρ y z=p:=by
    change C.symm (c30rTod5NativeFiniteRindlerPoint (ρ*axisRead 1 z) (κ*axisRead 0 z)
      (y.1+ρ*axisRead 2 z,y.2+ρ*axisRead 3 z))=_
    rw [z0,z1,z2,z3,mul_one,mul_zero,add_zero,add_zero]
  have tp:DifferentiableAt ℝ t p:=by
    rw [←pe]
    exact ((c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room
      1 1 κ ρ kp rp y).2.2 z (by rw [z1];norm_num)).2
  let τ:=c30rTod5NativeFiniteRindlerClock κ 1
  have cp:C p=c30rTod5NativeFiniteRindlerPoint ρ (κ*h) y:=C.apply_symm_apply _
  have td:DifferentiableAt ℝ τ (C p):=by
    have D:=tp.comp (C p) C.symm.differentiableAt
    have eqT:t∘C.symm=τ:=by funext w;change τ (C (C.symm w))=τ w;rw [C.apply_symm_apply]
    rw [eqT] at D
    exact D
  have read(v:E):ρ*fderiv ℝ t p v=
      (Real.cosh (κ*h)*(C v).1-Real.sinh (κ*h)*(C v).2.1)/κ:=by
    have F:fderiv ℝ t p=(fderiv ℝ τ (C p)).comp C.toContinuousLinearMap:=by
      change fderiv ℝ (τ∘C) p=(fderiv ℝ τ (C p)).comp C.toContinuousLinearMap
      rw [fderiv_comp p td C.differentiableAt,C.fderiv]
    rw [F,ContinuousLinearMap.comp_apply,cp]
    change ρ*fderiv ℝ (c30rTod5NativeFiniteRindlerClock κ 1) (c30rTod5NativeFiniteRindlerPoint ρ (κ*h) y) (C v)=_
    simpa only [Real.log_one,add_zero] using
      (c30rTod5_the_true_unequal_normal_ratio_clock_reads_the_old_time_and_its_actual_full_regular_covector
        κ 1 ρ h kp rp y).2 (C v)
  have hb: |κ*h|≤κ*H:=by rw [abs_mul,abs_of_pos kp];exact mul_le_mul_of_nonneg_left hB kp.le
  have e₁:=Real.exp_le_exp.mpr ((le_abs_self (κ*h)).trans hb)
  have e₂:=Real.exp_le_exp.mpr ((neg_le_abs (κ*h)).trans hb)
  have hc:|Real.cosh (κ*h)|≤Real.exp (κ*H):=by
    rw [Real.cosh_eq,abs_of_nonneg (by positivity)]
    linarith only [e₁,e₂]
  have hs:|Real.sinh (κ*h)|≤Real.exp (κ*H):=by
    rw [Real.sinh_eq,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num)).mpr
    calc
      _ ≤ |Real.exp (κ*h)|+|Real.exp (-(κ*h))| := abs_sub _ _
      _ ≤ Real.exp (κ*H)+Real.exp (κ*H) := by
        rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
        exact add_le_add e₁ e₂
      _ = _ := by ring
  have p0: |(C (eAxis i)).1|≤1:=by
    change |eAxis i 0|≤1
    fin_cases i <;> simp [eAxis]
  have p1: |(C (eAxis i)).2.1|≤1:=by
    change |eAxis i 1|≤1
    fin_cases i <;> simp [eAxis]
  have A: |ρ*fderiv ℝ t p (eAxis i)|≤2*Real.exp (κ*H)/κ:=by
    rw [read,abs_div,abs_of_pos kp]
    apply div_le_div_of_nonneg_right _ kp.le
    calc
      _≤|Real.cosh (κ*h)*(C (eAxis i)).1|+|Real.sinh (κ*h)*(C (eAxis i)).2.1|:=abs_sub _ _
      _≤Real.exp (κ*H)*1+Real.exp (κ*H)*1:=by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hc p0 (abs_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul hs p1 (abs_nonneg _) (Real.exp_pos _).le)
      _=_:=by ring
  have sym:chartB G p V (eAxis i)=chartB G p (eAxis i) V:=
    c30rLead14_written_symm_of_same_matrix G p V (eAxis i)
      (fun a b=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M a b) gs).symm)
  rw [sym,show V=graphActualTemporalObserver G t p from rfl,
    c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector G t p (eAxis i) gd Qp,
    abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg Q)]
  have ident:|fderiv ℝ t p (eAxis i)|/Real.sqrt Q=
      |ρ*fderiv ℝ t p (eAxis i)|/(ρ*Real.sqrt Q):=by
    rw [abs_mul,abs_of_pos rp]
    field_simp [rp.ne',(Real.sqrt_pos.mpr Qp).ne']
  rw [ident]
  exact (div_le_div_of_nonneg_right A (mul_pos rp (Real.sqrt_pos.mpr Qp)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr mp) sq)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_real_finite_time_observer_has_uniform_pairings_on_all_four_regular_columns_from_the_actual_inverse_clock_scale

