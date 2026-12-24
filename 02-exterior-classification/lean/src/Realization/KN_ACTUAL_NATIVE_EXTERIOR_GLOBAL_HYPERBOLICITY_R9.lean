import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_SIGNATURE_R7
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OBSERVER_JOINT_SMOOTH_R8
import TOD2_REALIZATION_ACTUAL_SMOOTH_JOINT_FAMILY_VELOCITY_R2
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_SMOOTH_METRIC_R9
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_CAUSAL_CLOCK_AND_SLAB_R7

/-! Original Kerr–Newman whole exterior in its real atlas. The
observer, Lorentz frame, clock inequality and compact diamond are
paid by one exact metric; no causal slab or time direction is assumed. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_original_native_BL_exterior_is_globally_hyperbolic (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=knActualNativeBLMetric P
    let V:=knActualNativeBLObserver P
    SmoothTwoTensor g∧LorentzSignature g∧ContinuousDirection V∧
      (∀x,g x (V x) (V x)<0)∧GlobalHyperbolicityOn g V univ := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P) :=
    kn_actual_original_exterior_has_published_four_axis_manifold P
  let g:=knActualNativeBLMetric P
  let V:=knActualNativeBLObserver P
  change SmoothTwoTensor g∧LorentzSignature g∧ContinuousDirection V∧
    (∀x,g x (V x) (V x)<0)∧GlobalHyperbolicityOn g V univ
  let f:=fun a:ℝ×KNExteriorCarrier P=>knActualBLObserverCurve P a.2 a.1
  have F : ContMDiff (RModel.prod STModel) STModel ∞ f :=
    kn_actual_native_observer_curve_jointly_smooth P
  have Z : ∀x,f (0,x)=x := kn_actual_BL_observer_curve_starts_at_same_original_point P
  have ⟨S,VC⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity f F Z
  have M (i:Fin 5) := kn_actual_native_observations_smooth_in_published_atlas P i
  have D (i:Fin 5) (x:KNExteriorCarrier P) :
      MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) x :=
    (M i).contMDiffAt.mdifferentiableAt (by simp)
  have C (i:Fin 5) := (M i).continuous
  have VD (x:KNExteriorCarrier P) :=
    kn_actual_manifold_BL_observer_has_its_own_true_slots P x
      ((S x).contMDiffAt.mdifferentiableAt (by simp)) (fun i=>D i x)
  have GS := kn_actual_native_BL_metric_is_smooth_in_every_ambient_chart P M
  have ⟨VT,hL⟩:=kn_actual_native_exterior_clock_is_timelike_and_pays_Lorentz_signature P V
    (kn_actual_original_native_BL_velocity_injective_on_its_true_tangent P) VD
  exact ⟨GS,hL,VC,VT,kn_actual_original_native_BL_exterior_GH_reduces_to_same_smooth_fields P
    V VD C D GS hL VC VT⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_native_BL_exterior_is_globally_hyperbolic
