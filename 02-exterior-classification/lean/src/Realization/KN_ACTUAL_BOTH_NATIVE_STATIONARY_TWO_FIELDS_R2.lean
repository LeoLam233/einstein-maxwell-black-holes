import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_STATIONARY_TRANSLATION_R4

/-! Genuine time translation preserves both covariant fields in
the same KN and MP charts, through the actual velocity map. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1370000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_open_two_fields_preserved_by_true_time_translation
    (P:Parameters) (U:Opens ℝ) (ε Qe Qm:ℝ) :
    let C:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
    let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(t:ℝ) (x:C) (u v:TVec x),
      let f:=knActualNativeOpenTimeTranslation U t
      let J:=mfderiv STModel STModel f x
      knActualNativeSignedMetric P U ε (f x) (J u) (J v)=knActualNativeSignedMetric P U ε x u v∧
      knActualNativeOpenFaraday P U Qe Qm (f x) (J u) (J v)=knActualNativeOpenFaraday P U Qe Qm x u v := by
  intro C
  let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
  let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(t:ℝ) (x:C) (u v:TVec x),_
  intro t x u v f J
  have D (w:TVec x) : knActualNativeOpenVelocity U (f x) (J w)=knActualNativeOpenVelocity U x w:=
    kn_actual_native_open_translation_differential_preserves_its_five_physical_slots U t x w
  have A:=kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U ε Qe Qm (f x) (J u) (J v)
  have B:=kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U ε Qe Qm x u v
  have k₀ := A.1
  have k₁ := A.2
  change _=knActualWholeSphereSignedBilinear (radialA P x.2.1.val) P.spin
    (radialDelta P x.2.1.val) ε x.2.2.val (knActualNativeOpenVelocity U (f x) (J u))
      (knActualNativeOpenVelocity U (f x) (J v)) at k₀
  change _=knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val (knActualNativeOpenVelocity U (f x) (J u))
      (knActualNativeOpenVelocity U (f x) (J v)) at k₁
  rw [D u,D v] at k₀ k₁
  exact ⟨k₀.trans B.1.symm,k₁.trans B.2.symm⟩

theorem kn_actual_original_BL_two_fields_preserved_by_true_time_translation
    (P:Parameters) (Qe Qm:ℝ) :
    let X:=KNExteriorCarrier P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knExteriorOpenRadial P)):=knActualCarrierCharts (knExteriorOpenRadial P)
    let _ : ChartedSpace E (KNTrueOpenProduct (knExteriorOpenRadial P)):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(t:ℝ) (x:X) (u v:TVec x),
      let f:=knActualNativeOpenTimeTranslation (knExteriorOpenRadial P) t
      let J:=mfderiv STModel STModel f x
      knActualNativeBLMetric P (f x) (J u) (J v)=knActualNativeBLMetric P x u v∧
      knActualNativeBLFaraday P Qe Qm (f x) (J u) (J v)=knActualNativeBLFaraday P Qe Qm x u v := by
  intro X
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knExteriorOpenRadial P)):=knActualCarrierCharts (knExteriorOpenRadial P)
  let _ : ChartedSpace E (KNTrueOpenProduct (knExteriorOpenRadial P)):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(t:ℝ) (x:X) (u v:TVec x),_
  intro t x u v f J
  have D (w:TVec x) : knActualNativeBLVelocity P (f x) (J w)=knActualNativeBLVelocity P x w:=
    kn_actual_native_open_translation_differential_preserves_its_five_physical_slots (knExteriorOpenRadial P) t x w
  refine ⟨?_,?_⟩
  · let b:=knActualWholeSphereExteriorBilinear (radialA P x.2.1.val) P.spin
      (radialDelta P x.2.1.val) x.2.2.val
    change b (knActualNativeBLVelocity P (f x) (J u)) (knActualNativeBLVelocity P (f x) (J v))=
      b (knActualNativeBLVelocity P x u) (knActualNativeBLVelocity P x v)
    exact congrArg₂ (fun a c:KNModelVelocity=>b a c) (D u) (D v)
  · have A:=kn_actual_native_BL_Faraday_exact_same_g_differentials P Qe Qm (f x) (J u) (J v)
    change _=knNativeDyonicPencil P.spin x.2.1.val Qe Qm x.2.2.val (knActualNativeBLVelocity P (f x) (J u))
      (knActualNativeBLVelocity P (f x) (J v)) at A
    rw [D u,D v] at A
    exact A.trans (kn_actual_native_BL_Faraday_exact_same_g_differentials P Qe Qm x u v).symm

end
end EMClassification.KNConverse

#print axioms EMClassification.KNConverse.kn_actual_native_open_two_fields_preserved_by_true_time_translation
#print axioms EMClassification.KNConverse.kn_actual_original_BL_two_fields_preserved_by_true_time_translation
