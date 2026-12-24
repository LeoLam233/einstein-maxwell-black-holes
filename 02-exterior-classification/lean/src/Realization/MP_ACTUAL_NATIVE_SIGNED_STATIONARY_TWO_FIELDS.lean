import TOD2_REALIZATION_MP_ACTUAL_BUNDLED_SIGNED_FIELDS_ON_TRUE_PRODUCT_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_STATIONARY_TRANSLATION_R4

namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1370000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_native_open_two_fields_preserved_by_true_time_translation
    (P:MPCenters k) (i:Fin k) (U:Opens ℝ) (ε:ℝ) :
    let C:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
    let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(t:ℝ) (x:C) (u v:TVec x),
      let f:=knActualNativeOpenTimeTranslation U t
      let J:=mfderiv STModel STModel f x
      mpActualSignedProductMetric U P i ε (f x) (J u) (J v)=mpActualSignedProductMetric U P i ε x u v∧
      mpActualSignedProductFaraday U P i ε (f x) (J u) (J v)=mpActualSignedProductFaraday U P i ε x u v := by
  intro C
  let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
  let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(t:ℝ) (x:C) (u v:TVec x),_
  intro t x u v f J
  have D (w:TVec x) : knActualNativeOpenVelocity U (f x) (J w)=knActualNativeOpenVelocity U x w:=
    kn_actual_native_open_translation_differential_preserves_its_five_physical_slots U t x w
  have A:=mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε (f x) (J u) (J v)
  have B:=mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε x u v
  rw [D u,D v] at A
  exact ⟨A.1.trans B.1.symm,A.2.trans B.2.symm⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_open_two_fields_preserved_by_true_time_translation
