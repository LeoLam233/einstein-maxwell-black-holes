import C30RTod5TheActualHarmonicLogGramCongruenceAndItsFixedCompactDiagonalFactorsKeepEveryTrueDerivativeR2
import C30RTod5TheActualLocalInverseOfTheSamePhysicalWrittenIsometryPreservesItsCompleteMetricGermR3

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

def c30rTod5CartesianClockMultiplier (ν:ℝ)(i:Ix4):ℝ :=
  if i=0 then ν else 1

def c30rTod5TrueAffineHarmonicLogRoom (q:V)(e ν:ℝ)(z:E):E :=
  actualAxisRepack.symm (0,q)+e •
    ((ν*axisRead 0 z) • eAxis 0+Real.log (axisRead 1 z) • eAxis 1+
      axisRead 2 z • eAxis 2+axisRead 3 z • eAxis 3)

def c30rTod5TrueAffineHarmonicLogRoomInverse (q:V)(e ν:ℝ)(w:E):E :=
  let x:=e⁻¹ • ((actualAxisRepack w).2-q)
  (w 0/(e*ν)) • eAxis 0+Real.exp (x 0) • eAxis 1+x 1 • eAxis 2+x 2 • eAxis 3

theorem c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column
    (q:V)(e ν:ℝ)(z:E)(zp:0<axisRead 1 z):
    let F:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    actualAxisRepack (F z)=(e*ν*axisRead 0 z,q+e • c30rTod5HarmonicLogSpatialReceiver z) ∧
    ContDiffAt ℝ ∞ F z ∧
    ∀(u:E)(i:Ix4),fderiv ℝ F z u i=
      e*c30rTod5CartesianClockMultiplier ν i*c30rTod5HarmonicLogAxisFactor z i*u i:=by
  intro F
  let p:=fun w:E=>(ν*axisRead 0 w) • eAxis 0+Real.log (axisRead 1 w) • eAxis 1+
      axisRead 2 w • eAxis 2+axisRead 3 w • eAxis 3
  have fst:(actualAxisRepack (p z)).1=ν*axisRead 0 z:=by
    change p z 0=_
    simp [p,eAxis]
  have snd:(actualAxisRepack (p z)).2=c30rTod5HarmonicLogSpatialReceiver z:=by
    apply PiLp.ext
    intro i
    change p z i.succ=_
    fin_cases i <;> simp [p,eAxis,c30rTod5HarmonicLogSpatialReceiver,endUnitAxis]
  have cols:actualAxisRepack (F z)=(e*ν*axisRead 0 z,q+e • c30rTod5HarmonicLogSpatialReceiver z):=by
    change actualAxisRepack (actualAxisRepack.symm (0,q)+e • p z)=_
    rw [map_add,map_smul,actualAxisRepack.apply_symm_apply]
    exact Prod.ext (by change (0:ℝ)+e*(actualAxisRepack (p z)).1=_;rw [zero_add,fst];ring)
      (by change q+e • (actualAxisRepack (p z)).2=_;rw [snd])
  have logS:ContDiffAt ℝ ∞ (fun w:E=>Real.log (axisRead 1 w)) z:=
    (Real.contDiffAt_log.mpr zp.ne').comp z (axisRead 1).contDiff.contDiffAt
  have tS : ContDiffAt ℝ ∞ (fun w:E=>ν*axisRead 0 w) z :=
    contDiffAt_const.mul (axisRead 0).contDiff.contDiffAt
  have S:ContDiffAt ℝ ∞ p z:=by
    exact (((tS.smul contDiffAt_const).add (logS.smul contDiffAt_const)).add
      ((axisRead 2).contDiff.contDiffAt.smul contDiffAt_const)).add
      ((axisRead 3).contDiff.contDiffAt.smul contDiffAt_const)
  have dlog:HasFDerivAt (fun w:E=>Real.log (axisRead 1 w)) ((axisRead 1 z)⁻¹ • axisRead 1) z:=
    (Real.hasDerivAt_log zp.ne').comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have t:HasFDerivAt (fun w:E=>ν*axisRead 0 w) (ν • axisRead 0) z:=
    (axisRead 0).hasFDerivAt.const_mul ν
  let J: E→L[ℝ]E := ((ν • axisRead 0).smulRight (eAxis 0))+
      (((axisRead 1 z)⁻¹ • axisRead 1).smulRight (eAxis 1))+
      ((axisRead 2).smulRight (eAxis 2))+((axisRead 3).smulRight (eAxis 3))
  have dψ:HasFDerivAt p J z :=
    (((t.smul_const (eAxis 0)).add (dlog.smul_const (eAxis 1))).add
      ((axisRead 2).hasFDerivAt.smul_const (eAxis 2))).add ((axisRead 3).hasFDerivAt.smul_const (eAxis 3))
  have D:=(dψ.const_smul e).const_add (actualAxisRepack.symm ((0:ℝ),q))
  refine ⟨cols,contDiffAt_const.add (S.const_smul e),?_⟩
  intro u i
  have dF : HasFDerivAt F (e • J) z := D
  rw [dF.fderiv]
  fin_cases i <;>
    simp [c30rTod5CartesianClockMultiplier,c30rTod5HarmonicLogAxisFactor,ContinuousLinearMap.smulRight_apply,
      J,eAxis,axisRead] <;> ring

theorem c30rTod5_the_true_compensated_cartesian_and_logarithmic_rooms_are_exact_smooth_local_inverses
    (q:V)(e ν:ℝ)(ep:e≠0)(νp:ν≠0):
    let F:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    let I:=c30rTod5TrueAffineHarmonicLogRoomInverse q e ν
    ContDiff ℝ ∞ I ∧ (∀w:E,F (I w)=w) ∧ ∀z:E,0<axisRead 1 z→I (F z)=z:=by
  intro F I
  let X:=fun w:E=>e⁻¹ • ((actualAxisRepack w).2-q)
  have XS:ContDiff ℝ ∞ X:=
    ((contDiff_snd.comp actualAxisRepack.contDiff).sub contDiff_const).const_smul e⁻¹
  have Is:ContDiff ℝ ∞ I:=by
    unfold I c30rTod5TrueAffineHarmonicLogRoomInverse
    change ContDiff ℝ ∞ (fun w:E=>
      ((axisRead 0 w)/(e*ν)) • eAxis 0+Real.exp (X w 0) • eAxis 1+X w 1 • eAxis 2+X w 2 • eAxis 3)
    exact (((((axisRead 0).contDiff.div_const _).smul contDiff_const).add
      (((normActualEuclideanAxisProjection (0:Ix3)).contDiff.comp XS).exp.smul contDiff_const)).add
      (((normActualEuclideanAxisProjection (1:Ix3)).contDiff.comp XS).smul contDiff_const)).add
      (((normActualEuclideanAxisProjection (2:Ix3)).contDiff.comp XS).smul contDiff_const)
  have read(w:E)(i:Ix4):I w i=
      (![w 0/(e*ν),Real.exp (X w 0),X w 1,X w 2]:Ix4→ℝ) i:=by
    fin_cases i <;> simp [I,X,c30rTod5TrueAffineHarmonicLogRoomInverse,eAxis]
  have xcan(w:E)(i:Ix3):X w i=e⁻¹*(w i.succ-q i):=rfl
  have loc(w:E):0<axisRead 1 (I w):=by
    change 0<I w 1
    rw [read]
    exact Real.exp_pos _
  refine ⟨Is,?_,?_⟩
  · intro w
    have p := (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column
      q e ν (I w) (loc w)).1
    apply actualAxisRepack.injective
    change actualAxisRepack (F (I w))=_
    rw [p]
    apply Prod.ext
    · change e*ν*I w 0=w 0
      rw [read w 0]
      change e*ν*(w 0/(e*ν))=w 0
      field_simp [ep,νp]
    · apply PiLp.ext
      intro i
      change q i+e*c30rTod5HarmonicLogSpatialReceiver (I w) i=w i.succ
      fin_cases i <;>
        simp [c30rTod5HarmonicLogSpatialReceiver,read,axisRead,endUnitAxis,Real.log_exp,xcan] <;>
        field_simp [ep] <;> ring
  · intro z zp
    have p := (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column
      q e ν z zp).1
    have t:(F z) 0=e*ν*z 0:=congrArg Prod.fst p
    have s:X (F z)=c30rTod5HarmonicLogSpatialReceiver z:=by
      change e⁻¹ • ((actualAxisRepack (F z)).2-q)=_
      rw [p]
      change e⁻¹ • ((q+e • c30rTod5HarmonicLogSpatialReceiver z)-q)=_
      rw [add_comm q,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ep,one_smul]
    have zp' : 0 < z 1 := zp
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [read,t,s,c30rTod5HarmonicLogSpatialReceiver,endUnitAxis,axisRead,Real.exp_log zp'] <;>
      (try field_simp [ep,νp])

set_option maxHeartbeats 0 in
/-- The normalized AF comparison field is the pullback of the original
stationary Cartesian field, not just a nearby Minkowski metric. The time
and spatial rulers need not agree; the metric scale is constant. -/
theorem c30rTod5_the_actual_affine_logarithmic_renormalization_is_a_true_metric_germ_in_both_directions
    (B:V→Mat)(q:V)(e ν ℓ:ℝ)(ep:0<e)(νp:0<ν)(z:E)(zp:0<axisRead 1 z):
    let F:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    let I:=c30rTod5TrueAffineHarmonicLogRoomInverse q e ν
    let G:Cov2:=fun w=>(ℓ/e)^2 • B (actualAxisRepack w).2
    let a:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let H:=c30rTod5HarmonicLogWrittenMetric (fun (x:V) i j=>a i*a j*B (q+e • x) i j)
    WrittenIsometryAt H G F z ∧ WrittenIsometryAt G H I (F z) := by
  intro F I G a H
  have room:∀x:E,0<axisRead 1 x→∀u v,immersionMetric G F x u v=chartB H x u v:=by
    intro x xp u v
    obtain ⟨r,_,d⟩:=c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q e ν x xp
    change chartB G (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)=chartB H x u v
    rw [chartB_eval,chartB_eval]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((ℓ/e)^2*B (actualAxisRepack (F x)).2 i j)*(fderiv ℝ F x u i*fderiv ℝ F x v j)=_
    rw [r,d u i,d v j]
    unfold H c30rTod5HarmonicLogWrittenMetric c30rTod5HarmonicLogWrittenEntryFactor a
    field_simp [ep.ne'] <;> ring
  have S:=c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q e ν z zp
  have pos : ∀ᶠ x in 𝓝 z, 0 < axisRead 1 x :=
    (isOpen_Ioi.preimage (axisRead 1).continuous).eventually_mem zp
  have W:WrittenIsometryAt H G F z:=
    ⟨S.2.1.of_le (by simp),pos.mono (fun x p=>room x p)⟩
  obtain ⟨si,fi,iz⟩:=c30rTod5_the_true_compensated_cartesian_and_logarithmic_rooms_are_exact_smooth_local_inverses q e ν ep.ne' νp.ne'
  exact ⟨W,c30rTod5_the_true_local_inverse_of_a_physical_written_isometry_carries_its_entire_original_metric_germ
    H G F I z W (si.contDiffAt.of_le (by simp)) (iz z zp) (Eventually.of_forall fi)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_affine_logarithmic_renormalization_is_a_true_metric_germ_in_both_directions
