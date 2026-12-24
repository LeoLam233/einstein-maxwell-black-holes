import TOD2_REALIZATION_KN_ORIGINAL_NORMALIZED_ELECTROVAC_OFF_AXIS_R14
import TOD2_REALIZATION_KN_MASS_PULL_SAME_ACTUAL_MAXWELL_R10
import TOD2_REALIZATION_KN_TRUE_DYONIC_MODEL_ELECTROVAC

/-! C30R §9 actual off-axis electrovac, arbitrary physical mass
and both independently specified signed electric/magnetic charges.
The strict-to-extremal endpoint is retained in Parameters. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform
noncomputable section
set_option autoImplicit false

theorem kn_original_actual_electrovac_for_every_physical_mass
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (readRealTwo (actualKNWrittenEM P)) y :=
  kn_original_arbitrary_mass_written_EinsteinMaxwell_from_unit
    kn_original_unit_mass_written_chart_is_exact_electrovac P y hy

theorem kn_original_actual_off_axis_dyonic_electrovac
    (M a Qe Qm:ℝ) (M0:0<M) (ext:a^2+Qe^2+Qm^2≤M^2)
    (y:SpaceTimeModel)
    (hy:y∈actualKNPositiveOrientationBox (outer (knPhysicalDyonicParameters M a Qe Qm M0 ext))) :
    let P := knPhysicalDyonicParameters M a Qe Qm M0 ext
    EinsteinMaxwellAt (actualKNWrittenMetric P) (knDyonicOriginalWrittenFaraday P Qe Qm) y :=
  kn_original_same_metric_dyonic_electrovac_of_pure_model _ Qe Qm y hy
    (kn_original_actual_electrovac_for_every_physical_mass _ y hy)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_actual_electrovac_for_every_physical_mass
#print axioms EMClassification.KNConverse.kn_original_actual_off_axis_dyonic_electrovac
