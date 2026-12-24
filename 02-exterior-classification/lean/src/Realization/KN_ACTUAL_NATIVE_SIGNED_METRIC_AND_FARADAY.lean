import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The same actual five native differentials define both tensors in
each true signed collar; no polar data are part of a physical input. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable (P:Parameters) (U:Opens ℝ) [ChartedSpace E (KNTrueOpenProduct U)]

def knActualNativeSignedMetric (ε:ℝ) : MetricField (KNTrueOpenProduct U) :=
  fun x=>by
    change E→L[ℝ]E→L[ℝ]ℝ
    let J:E→L[ℝ]KNModelVelocity:=knActualNativeOpenVelocity U x
    let B:=knActualWholeSphereSignedBilinear (radialA P x.2.1.val) P.spin
      (radialDelta P x.2.1.val) ε x.2.2.val
    exact ((ContinuousLinearMap.compL ℝ E KNModelVelocity ℝ).flip J).comp (B.comp J)

def knActualNativeOpenFaraday (Qe Qm:ℝ) : MetricField (KNTrueOpenProduct U) :=
  fun x=>by
    change E→L[ℝ]E→L[ℝ]ℝ
    let J:E→L[ℝ]KNModelVelocity:=knActualNativeOpenVelocity U x
    let B:=knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val
    exact ((ContinuousLinearMap.compL ℝ E KNModelVelocity ℝ).flip J).comp (B.comp J)

theorem kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns
    (ε Qe Qm:ℝ) (x:KNTrueOpenProduct U) (u v:TVec x) :
    let J:=knActualNativeOpenVelocity U x
    knActualNativeSignedMetric P U ε x u v=
      knActualWholeSphereSignedBilinear (radialA P x.2.1.val) P.spin (radialDelta P x.2.1.val) ε
        x.2.2.val (J u) (J v) ∧
    knActualNativeOpenFaraday P U Qe Qm x u v=
      knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val (J u) (J v) :=
  ⟨rfl,rfl⟩

theorem kn_actual_native_signed_Faraday_actual_alternating
    (Qe Qm:ℝ) (x:KNTrueOpenProduct U) (u:TVec x) :
    knActualNativeOpenFaraday P U Qe Qm x u u=0 :=
  (kn_native_real_electric_and_magnetic_pencil_is_alternating P.spin x.2.1.val Qe Qm
    x.2.2.val (knActualNativeOpenVelocity U x u)).2.2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns
#print axioms EMClassification.KNConverse.kn_actual_native_signed_Faraday_actual_alternating
