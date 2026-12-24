import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVABLE_PRICE_R2
import TOD2_REALIZATION_KN_ACTUAL_GLUED_STATIONARY_ACTION_R2

namespace EMClassification.KNConverse
open Set Function Metric
noncomputable section
set_option autoImplicit false

def knExteriorGenuineObservations (P:Parameters) (i:Fin 5) (z:KNExteriorCarrier P) : ℝ :=
  knActualNativeObservable z.1 z.2.1.val z.2.2.val i

theorem kn_actual_original_observations_control_actual_product_distance
    (P:Parameters) (x y:KNExteriorCarrier P) :
    dist x y≤‖fun i=>knExteriorGenuineObservations P i y-knExteriorGenuineObservations P i x‖ := by
  let B:=‖fun i=>knExteriorGenuineObservations P i y-knExteriorGenuineObservations P i x‖
  have b0 : 0≤B := norm_nonneg _
  have read (i:Fin 5) :
      |knExteriorGenuineObservations P i y-knExteriorGenuineObservations P i x|≤B := by
    have H := (pi_norm_le_iff_of_nonneg b0).1
      (show ‖fun i=>knExteriorGenuineObservations P i y-knExteriorGenuineObservations P i x‖≤B from le_rfl) i
    simpa only [Real.norm_eq_abs] using H
  change dist x y≤B
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq,abs_sub_comm]
    simpa only [knExteriorGenuineObservations,knActualNativeObservable,Fin.cases_zero] using read 0
  · rw [Prod.dist_eq]
    apply max_le
    · change dist x.2.1.val y.2.1.val≤B
      rw [Real.dist_eq,abs_sub_comm]
      simpa only [knExteriorGenuineObservations,knActualNativeObservable,Fin.cases_succ,
        Fin.cases_zero] using read (Fin.succ (0:Fin 4))
    · change dist x.2.2.val y.2.2.val≤B
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg b0).2
      intro i
      change |x.2.2.val i-y.2.2.val i|≤B
      rw [abs_sub_comm]
      simpa only [knExteriorGenuineObservations,knActualNativeObservable,Fin.cases_succ] using
        read i.succ.succ

theorem kn_actual_original_observations_continuous (P:Parameters) :
    ∀i:Fin 5,Continuous (knExteriorGenuineObservations P i) := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change Continuous (fun z:KNExteriorCarrier P=>z.1)
    exact continuous_fst
  · refine Fin.cases ?_ (fun k=>?_) j
    · change Continuous (fun z:KNExteriorCarrier P=>z.2.1.val)
      exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    · change Continuous (fun z:KNExteriorCarrier P=>z.2.2.val k)
      exact (continuous_apply k).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_observations_control_actual_product_distance
#print axioms EMClassification.KNConverse.kn_actual_original_observations_continuous
