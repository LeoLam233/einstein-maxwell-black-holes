import TOD2_REALIZATION_MP_ACTUAL_Q_SPHERE_OBSERVATIONS_AND_COLUMNS_ANALYTIC_R3
import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_COLLAR_HOMEOMORPH_TO_ORIGINAL_EXTERIOR_R4
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual map from the positive side of the original signed q
room to the old Cartesian exterior has exactly the derivative
used by the physical MP pullback formulas. -/
namespace EMClassification.MPCenters
open Set Function Filter Matrix KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
local notation "V" => KNModelVelocity
variable {k:ℕ}

def mpActualCartesianAssemblyCLM : (ℝ×Spatial)→L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ Spatial).smulRight (eAxis 0)+
   ∑j:Ix3,((ContinuousLinearMap.proj (R:=ℝ) j : Spatial→L[ℝ]ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Spatial)).smulRight (eAxis j.succ)

theorem mp_actual_cartesian_assembly_CLM_exact (a:ℝ×Spatial) :
    mpActualCartesianAssemblyCLM a=actualMPAssembleCartesian a := by
  simp [mpActualCartesianAssemblyCLM,actualMPAssembleCartesian]

def mpActualPositiveQCartesianMap (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E) : E :=
  mpActualCartesianAssemblyCLM (P.mpActualPhysicalSingularClockShift i ε
    (axisRead 0 z,(mpActualSignedQPoint z).1,(mpActualSignedQPoint z).2))

theorem mp_actual_positive_Q_written_cartesian_smooth
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E)
    (R:0<axisRead 1 z) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ (P.mpActualPositiveQCartesianMap i ε) z := by
  have T : ContDiffAt ℝ ∞ (axisRead 0) z := (axisRead 0).contDiff.contDiffAt
  have r : ContDiffAt ℝ ∞ (axisRead 1) z := (axisRead 1).contDiff.contDiffAt
  have x : ContDiffAt ℝ ∞ (fun y=>(mpActualSignedQPoint y).2) z :=
    (mp_actual_signed_Q_frame_base_and_all_columns_analytic z Q).1.contDiffAt.snd
  let m:=P.mass i
  let h:=P.actualMPRegularBase i
  have m0 (a:ℝ):ContDiffAt ℝ ∞ (fun _:E=>a) z:=contDiffAt_const
  have log : ContDiffAt ℝ ∞ (fun y=>Real.log (axisRead 1 y)) z :=
    (Real.contDiffAt_log.mpr R.ne').comp z r
  have J : ContDiffAt ℝ ∞ (fun y=>mpActualSignedShiftPrimitive m h (axisRead 1 y)) z := by
    unfold mpActualSignedShiftPrimitive
    exact (((m0 _).div r R.ne').neg.add ((m0 _).mul log)).add ((m0 _).mul r)
  have a : ContDiffAt ℝ ∞ (fun y=>axisRead 0 y-ε*mpActualSignedShiftPrimitive m h (axisRead 1 y)) z :=
    T.sub ((m0 ε).mul J)
  have b : ContDiffAt ℝ ∞ (fun y=>P.center i+axisRead 1 y • (mpActualSignedQPoint y).2) z :=
    contDiffAt_const.add (r.smul x)
  exact mpActualCartesianAssemblyCLM.contDiff.contDiffAt.comp z (a.prodMk b)

theorem mp_actual_positive_Q_written_cartesian_has_exact_shift_columns
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (z u:E)
    (R:0<axisRead 1 z) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    fderiv ℝ (P.mpActualPositiveQCartesianMap i ε) z u=
      actualMPAssembleCartesian (P.mpActualPhysicalSingularClockShiftVelocity i ε (axisRead 1 z)
        (mpActualSignedQPoint z).2 (mpActualSignedQColumn z u)) := by
  let c:=fun t:ℝ=>z+t • u
  let a:=fun t:ℝ=>axisRead 0 (c t)
  let b:=fun t:ℝ=>axisRead 1 (c t)
  let n:=fun t:ℝ=>(mpActualSignedQPoint (c t)).2
  have C : HasDerivAt c u 0 := by
    simpa only [c,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have aD : HasDerivAt a (axisRead 0 u) 0:=((axisRead 0).hasFDerivAt.comp_hasDerivAt 0 C)
  have bD : HasDerivAt b (axisRead 1 u) 0:=((axisRead 1).hasFDerivAt.comp_hasDerivAt 0 C)
  have nD : HasDerivAt n (mpActualSignedQColumn z u).2 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [n,c,mpActualSignedQPoint,mpActualSignedQColumn,map_add,map_smul,smul_eq_mul] using
      kn_actual_positive_latitude_slots_have_true_first_derivatives (axisRead 2 z) (axisRead 3 z)
        (axisRead 2 u) (axisRead 3 u) Q j
  have Rb : b 0=axisRead 1 z:=by simp [b,c]
  let A:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)
  have D₁ := (norm_MP_actual_shift_primitive_derivative (P.mass i) (P.actualMPRegularBase i)
    (axisRead 1 z) R).comp_of_eq 0 bD Rb.symm
  have D₂:=((bD.smul nD).const_add (P.center i))
  have D₀:HasDerivAt (fun t=>P.mpActualPositiveQCartesianMap i ε (c t))
      (mpActualCartesianAssemblyCLM
        (P.mpActualPhysicalSingularClockShiftVelocity i ε (axisRead 1 z)
          (mpActualSignedQPoint z).2 (mpActualSignedQColumn z u))) 0 := by
    have H:=((aD.sub (D₁.const_mul ε)).hasFDerivAt.prodMk D₂.hasFDerivAt).hasDerivAt
    have H₁:=mpActualCartesianAssemblyCLM.hasFDerivAt.comp_hasDerivAt 0 H
    simpa [mpActualPositiveQCartesianMap,mpActualPhysicalSingularClockShift,
      mpActualPhysicalSingularClockShiftVelocity,mpActualSignedQPoint,mpActualSignedQColumn,
      actualMPBlowupPosition,A,a,b,n,c,mul_assoc,add_comm,Function.comp_def] using H₁
  have cd : c 0=z:=by simp [c]
  have Hd: DifferentiableAt ℝ (P.mpActualPositiveQCartesianMap i ε) z :=
    (P.mp_actual_positive_Q_written_cartesian_smooth i ε z R Q).differentiableAt (by simp)
  have J : HasFDerivAt (P.mpActualPositiveQCartesianMap i ε)
      (fderiv ℝ (P.mpActualPositiveQCartesianMap i ε) z) (c 0) := cd.symm ▸ Hd.hasFDerivAt
  have H := J.comp_hasDerivAt 0 C
  exact (H.deriv.symm.trans D₀.deriv).trans (mp_actual_cartesian_assembly_CLM_exact _)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_cartesian_assembly_CLM_exact
#print axioms EMClassification.MPCenters.mp_actual_positive_Q_written_cartesian_smooth
#print axioms EMClassification.MPCenters.mp_actual_positive_Q_written_cartesian_has_exact_shift_columns
