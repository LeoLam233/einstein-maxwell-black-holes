import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP
import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION

/-! A real joint observer curve with explicitly specified time and
axial rows and an actual bounded native radial path. It lives in
the same native space at every angle, including both physical poles. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2200
set_option diagnostics true
local notation "E" => SpaceTimeModel

local instance knActualObserverCustomFourChart (U:Opens ℝ) :
    ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U

local instance knActualObserverCustomWrittenChart (U:Opens ℝ) :
    ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel

def knActualCustomNativeJointCurve (U:Opens ℝ)
    (c w:KNTrueOpenProduct U→ℝ) (r:ℝ×KNTrueOpenProduct U→ℝ)
    (R:∀p,r p∈U) (p:ℝ×KNTrueOpenProduct U) : KNTrueOpenProduct U :=
  (p.2.1+p.1*c p.2,⟨r p,R p⟩,knRotateUnitDirection (p.1*w p.2) p.2.2.2)

theorem kn_actual_custom_native_joint_curve_at_zero (U:Opens ℝ)
    (c w:KNTrueOpenProduct U→ℝ) (r:ℝ×KNTrueOpenProduct U→ℝ)
    (R:∀p,r p∈U) (R0:∀x:KNTrueOpenProduct U,r (0,x)=x.2.1.val)
    (x:KNTrueOpenProduct U) :
    knActualCustomNativeJointCurve U c w r R (0,x)=x := by
  apply Prod.ext
  · simp [knActualCustomNativeJointCurve]
  · exact Prod.ext (Subtype.ext (R0 x)) (by simp [knActualCustomNativeJointCurve,kn_actual_unit_direction_rotation_zero])

theorem kn_actual_custom_native_joint_curve_is_smooth (U:Opens ℝ)
    (c w:KNTrueOpenProduct U→ℝ) (r:ℝ×KNTrueOpenProduct U→ℝ)
    (R:∀p,r p∈U)
    (C:ContMDiff STModel RModel ∞ c) (W:ContMDiff STModel RModel ∞ w)
    (RC:ContMDiff (RModel.prod STModel) RModel ∞ r) :
    ContMDiff (RModel.prod STModel) STModel ∞ (knActualCustomNativeJointCurve U c w r R) := by
  let X:=KNTrueOpenProduct U
  let I:=RModel.prod STModel
  let f:=knActualCustomNativeJointCurve U c w r R
  let s:=fun p:ℝ×X=>p.2.1+p.1*c p.2
  let ang:=fun p:ℝ×X=>p.1*w p.2
  let n:=fun p:ℝ×X=>p.2.2.2
  have obs (i:Fin 5):ContMDiff I RModel ∞ (fun p:ℝ×X=>knGenuineProductObservations U i p.2) :=
    (kn_actual_open_product_observations_smooth_in_same_atlas U i).comp contMDiff_snd
  have S : ContMDiff I RModel ∞ s := (obs 0).add (contMDiff_fst.mul (C.comp contMDiff_snd))
  have Q : ContMDiff I RModel ∞ ang := contMDiff_fst.mul (W.comp contMDiff_snd)
  have N (j:Ix3) : ContMDiff I RModel ∞ (fun p:ℝ×X=>(n p).val j) := obs j.succ.succ
  have nc:Continuous n:=continuous_snd.comp (continuous_snd.comp continuous_snd)
  have Fc : Continuous f := S.continuous.prodMk ((RC.continuous.subtype_mk R).prodMk
    (kn_actual_unit_direction_rotation_continuous.comp (Q.continuous.prodMk nc)))
  apply kn_actual_smooth_into_native_open_from_exact_observations I U f Fc
  have Sin : ContMDiff I RModel ∞ (fun p:ℝ×X=>Real.sin (ang p)) := Real.contDiff_sin.contMDiff.comp Q
  have Cos : ContMDiff I RModel ∞ (fun p:ℝ×X=>Real.cos (ang p)) := Real.contDiff_cos.contMDiff.comp Q
  intro i
  fin_cases i
  · exact S
  · exact RC
  · exact (Cos.mul (N 0)).sub (Sin.mul (N 1))
  · exact (Sin.mul (N 0)).add (Cos.mul (N 1))
  · exact N 2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualCustomNativeJointCurve
#print axioms EMClassification.KNConverse.kn_actual_custom_native_joint_curve_at_zero
#print axioms EMClassification.KNConverse.kn_actual_custom_native_joint_curve_is_smooth
