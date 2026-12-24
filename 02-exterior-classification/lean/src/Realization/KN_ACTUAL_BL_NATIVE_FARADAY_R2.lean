import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The actual global Faraday tensor on the genuine KN carrier pulls
the two charge rows through the same five true differentials as g.
There is no independent magnetic atlas or charge degeneracy. -/
namespace EMClassification.KNConverse
open Set Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]

def knActualNativeBLFaraday (Qe Qm:ℝ) : MetricField (KNExteriorCarrier P) :=
  fun x=>by
    change SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ
    let J:SpaceTimeModel→L[ℝ]KNModelVelocity:=knActualNativeBLVelocity P x
    let B:=knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val
    exact ((ContinuousLinearMap.compL ℝ SpaceTimeModel KNModelVelocity ℝ).flip J).comp (B.comp J)

theorem kn_actual_native_BL_Faraday_exact_same_g_differentials
    (Qe Qm:ℝ) (x:KNExteriorCarrier P) (u v:TVec x) :
    knActualNativeBLFaraday P Qe Qm x u v=
      knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val
        (knActualNativeBLVelocity P x u) (knActualNativeBLVelocity P x v) := rfl

theorem kn_actual_native_BL_Faraday_is_alternating (Qe Qm:ℝ) :
    IsAlternating (knActualNativeBLFaraday P Qe Qm) := by
  intro x u
  rw [kn_actual_native_BL_Faraday_exact_same_g_differentials]
  exact (kn_native_real_electric_and_magnetic_pencil_is_alternating P.spin x.2.1.val Qe Qm x.2.2.val _).2.2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_BL_Faraday_exact_same_g_differentials
#print axioms EMClassification.KNConverse.kn_actual_native_BL_Faraday_is_alternating
