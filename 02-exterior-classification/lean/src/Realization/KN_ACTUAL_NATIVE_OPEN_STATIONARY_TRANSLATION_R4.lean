import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4

/-! The native time translations are jointly smooth on each
actual complete radial product, including both physical axes.
Their differential preserves all five true native slots. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "E" => SpaceTimeModel

def knActualNativeOpenTimeTranslation (U:Opens ℝ) (t:ℝ) (x:KNTrueOpenProduct U) :
    KNTrueOpenProduct U := (x.1+t,x.2)

theorem kn_actual_native_open_time_translation_observables (U:Opens ℝ) (t:ℝ)
    (x:KNTrueOpenProduct U) (i:Fin 5) :
    knGenuineProductObservations U i (knActualNativeOpenTimeTranslation U t x)=
      knGenuineProductObservations U i x+(if i=0 then t else 0) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp [knGenuineProductObservations,knActualNativeOpenTimeTranslation,knActualNativeObservable]

theorem kn_actual_native_open_time_translation_is_jointly_smooth (U:Opens ℝ) :
    let C:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
    let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞ (fun a:ℝ×C=>knActualNativeOpenTimeTranslation U a.1 a.2) := by
  let C:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let I:=RModel.prod STModel
  let X:=ℝ×C
  let f:=fun a:X=>knActualNativeOpenTimeTranslation U a.1 a.2
  change ContMDiff I STModel ∞ f
  have F : Continuous f := ((continuous_fst.comp continuous_snd).add continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)
  apply kn_actual_smooth_into_native_open_from_exact_observations I U f F
  intro i
  have h : knGenuineProductObservations U i∘f=(fun a:X=>knGenuineProductObservations U i a.2+
      (if i=0 then a.1 else 0)) :=
    funext (fun a=>kn_actual_native_open_time_translation_observables U a.1 a.2 i)
  rw [h]
  have R : ContMDiff I RModel ∞ (fun a:X=>knGenuineProductObservations U i a.2) :=
    (kn_actual_open_product_observations_smooth_in_same_atlas U i).comp contMDiff_snd
  by_cases hi:i=0
  · subst i
    change ContMDiff I RModel ∞ ((fun a:X=>knGenuineProductObservations U 0 a.2)+(Prod.fst:X→ℝ))
    exact R.add contMDiff_fst
  · simpa only [hi,ite_false,add_zero] using R

theorem kn_actual_native_open_translation_differential_preserves_its_five_physical_slots
    (U:Opens ℝ) :
    let C:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts U
    let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (t:ℝ) (x:C) (u:TVec x),
      let f:=knActualNativeOpenTimeTranslation U t
      knActualNativeOpenVelocity U (f x) (mfderiv STModel STModel f x u)=knActualNativeOpenVelocity U x u := by
  let C:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNTrueOpenProduct U):=
    kn_actual_original_carrier_smooth U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNTrueOpenProduct U):=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀ (t:ℝ) (x:C) (u:TVec x),_
  intro t x u f
  have FS : ContMDiff STModel STModel ∞ f :=
    (kn_actual_native_open_time_translation_is_jointly_smooth U).comp (contMDiff_const.prodMk contMDiff_id)
  have FD : MDifferentiableAt STModel STModel f x := FS.contMDiffAt.mdifferentiableAt (by simp)
  have obsEq (i:Fin 5) :
      (show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) (f x)
        (mfderiv STModel STModel f x u))=mfderiv STModel RModel (knGenuineProductObservations U i) x u := by
    obtain ⟨c,zero,CD,CV⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
    let g:=knGenuineProductObservations U i
    let a:=f∘c
    have a0:a 0=f x := congrArg f zero
    have C₀ : MDifferentiableAt STModel STModel f (c 0) := zero.symm ▸ FD
    have CDa : MDifferentiableAt RModel STModel a 0 := C₀.comp 0 CD
    have D (y:C) : MDifferentiableAt STModel RModel g y :=
      (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
    have O : HasDerivAt (g∘c) (mfderiv STModel RModel g x u) 0 := by
      apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve c g CD (D _)).congr_deriv
      rw [zero]
      exact congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel g x v)) CV
    have P : HasDerivAt (g∘a) (mfderiv STModel RModel g (f x) (mfderiv STModel STModel f x u)) 0 := by
      have F := actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve a g CDa (D _)
      have V : (show E from mfderiv RModel STModel a 0 (1:ℝ))=mfderiv STModel STModel f x u :=
        (mfderiv_comp_apply_of_eq (0:ℝ) FD CD zero (1:ℝ)).trans
          (congrArg (fun v:E=>(show E from mfderiv STModel STModel f x v)) CV)
      apply F.congr_deriv
      change (show ℝ from mfderiv STModel RModel g (a 0) (mfderiv RModel STModel a 0 (1:ℝ)))=_
      rw [a0]
      exact congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel g (f x) v)) V
    have Q : HasDerivAt (g∘a) (mfderiv STModel RModel g x u) 0 :=
      (O.add_const (if i=0 then t else 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s=>kn_actual_native_open_time_translation_observables U t (c s) i)
    exact P.unique Q
  exact Prod.ext (Prod.ext (obsEq 0) (obsEq 1)) (funext (fun i=>obsEq i.succ.succ))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_open_time_translation_observables
#print axioms EMClassification.KNConverse.kn_actual_native_open_time_translation_is_jointly_smooth
#print axioms EMClassification.KNConverse.kn_actual_native_open_translation_differential_preserves_its_five_physical_slots
