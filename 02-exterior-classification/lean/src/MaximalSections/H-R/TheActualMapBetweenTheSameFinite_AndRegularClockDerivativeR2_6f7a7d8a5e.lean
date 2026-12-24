import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3
import C30RTod5TheSameRegularTimeCovectorInheritsStrictPhysicalTemporalityFromTheScaledActualRoomR2

namespace EMClassification.Tod4
open Filter Set Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- The regular signed writer and the positive scaled writer are not
two independent Lorentz observers. If the four physical columns agree
up to the already recorded positive unit, the actual derivative gives
a linear isometry, and the same physical clock differentiates through
it with exactly that inverse unit. -/
theorem c30rTod5_the_same_true_regular_finite_ambient_map_gives_its_own_physical_isometry_and_covector_reading
    (G B:Cov2)(κ ε:ℝ)(kp:0<κ)(ep:0<ε)(y:ℝ×ℝ)(z:E)(r:0<axisRead 1 z):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let T:=c30rTod5ActualRegularFiniteTime κ
    let p:=F z
    let D:=ε⁻¹ • fderiv ℝ F z
    (∃J:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (J a) (J b)) →
    (∀a b,chartB G z a b=chartB B p (D a) (D b)) →
    ∃I:E≃L[ℝ]E, (∀a,I a=D a) ∧
      HasFDerivAt F (ε • (I:E→L[ℝ]E)) z ∧
      (∀a b,chartB G z a b=chartB B p (I a) (I b)) ∧
      ∀a,fderiv ℝ T p (I a)=ε⁻¹ * fderiv ℝ (axisRead 0) z a:=by
  intro F T p D shape pair
  obtain ⟨J,j⟩:=shape
  have DJ0(a:E)(a0:D a=0):a=0:=by
    by_contra ne
    have Ja:J a≠0:=fun h=>ne (J.injective (h.trans J.map_zero.symm))
    have gram(b:E):chartB G z a b=0:=by rw [pair,a0];simp
    have null:graphMinkowskiPair (J a) (J a)≤0:=by rw [←j,gram]
    have perp:graphMinkowskiPair (J a) (eAxis 0)=0:=by
      have e:=gram (J.symm (eAxis 0))
      rw [j,J.apply_symm_apply] at e
      exact e
    have bad:=c30rLead14_minkowski_causal_perp_written (J a) (eAxis 0) Ja null perp
    have pos:graphMinkowskiPair (eAxis 0) (eAxis 0)<0:=by
      norm_num [graphMinkowskiPair,eAxis]
    exact pos.not_ge bad
  have Di:Function.Injective D:=by
    intro a b h
    exact sub_eq_zero.mp (DJ0 (a-b) (by rw [map_sub,h,sub_self]))
  let I:E≃L[ℝ]E:=(LinearEquiv.ofBijective D.toLinearMap
    ⟨Di,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp Di⟩).toContinuousLinearEquiv
  have eq(a:E):I a=D a:=rfl
  have f:=c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room 1 1 κ ε kp ep y
  obtain ⟨tc,td⟩:=f.2.2 z r
  have fd:DifferentiableAt ℝ F z:=f.1.differentiable (by simp) z
  have Drel:fderiv ℝ F z=ε • (I:E→L[ℝ]E):=by
    apply ContinuousLinearMap.ext
    intro a
    change fderiv ℝ F z a=ε • I a
    rw [eq,show D=ε⁻¹ • fderiv ℝ F z from rfl,ContinuousLinearMap.smul_apply,smul_smul,mul_inv_cancel₀ ep.ne',one_smul]
  have td':HasFDerivAt (T∘F) ((axisRead 0):E→L[ℝ]ℝ) z:=
    (axisRead 0).hasFDerivAt.congr_of_eventuallyEq tc
  have df:=td.hasFDerivAt.comp z fd.hasFDerivAt
  have te:=df.unique td'
  refine ⟨I,eq,Drel ▸ fd.hasFDerivAt,?_,?_⟩
  · intro a b; rw [eq,eq,pair]
  · intro a
    rw [eq]
    change fderiv ℝ T p (ε⁻¹ • fderiv ℝ F z a)=_
    rw [map_smul,smul_eq_mul]
    change ε⁻¹ * ((fderiv ℝ T p).comp (fderiv ℝ F z)) a=_
    rw [te,(axisRead 0).fderiv]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_regular_finite_ambient_map_gives_its_own_physical_isometry_and_covector_reading
