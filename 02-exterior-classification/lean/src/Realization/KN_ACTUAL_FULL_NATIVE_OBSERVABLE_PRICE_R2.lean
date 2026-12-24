import TOD2_REALIZATION_KN_ACTUAL_FULL_CLOCK_SLAB_R3

/-! The original BL time/radius/unit sphere observables have one
true causal speed price. The sphere is the actual Cartesian embedded
unit sphere and the estimate is valid even at the poles. -/
namespace EMClassification.KNConverse
open Set
noncomputable section
set_option autoImplicit false

def knActualNativeObservable (t r:ℝ) (n:Fin 3→ℝ) : Fin 5→ℝ :=
  Fin.cases t (Fin.cases r n)

def knActualNativeObservableClockCost (P:Parameters) : ℝ := max 1 (3/P.M)

theorem kn_actual_native_observable_clock_cost_nonnegative (P:Parameters) :
    0≤knActualNativeObservableClockCost P :=
  zero_le_one.trans (le_max_left _ _)

theorem kn_actual_five_native_observables_speed_from_same_physical_cone
    (P:Parameters) (r dt dr:ℝ) (n dn:Fin 3→ℝ)
    (N:actualSphereSquare n=1) (Far:outer P<r) (TF:0<dt)
    (C:actualKNAmbientSphereSquare P r dt dr n dn≤0) :
    ∀i:Fin 5,|knActualNativeObservable dt dr dn i|≤knActualNativeObservableClockCost P*dt := by
  obtain ⟨R,_,S⟩ := kn_actual_causal_clock_speed_without_reparametrization P r dt dr n dn N Far TF C
  have Tv : 1*dt≤knActualNativeObservableClockCost P*dt :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) TF.le
  have Tv' : dt≤knActualNativeObservableClockCost P*dt := by simpa only [one_mul] using Tv
  have Sv : (3/P.M)*dt≤knActualNativeObservableClockCost P*dt :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) TF.le
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa only [knActualNativeObservable,Fin.cases_zero,abs_of_pos TF,one_mul] using Tv
  · refine Fin.cases ?_ (fun k=>?_) j
    · simpa only [knActualNativeObservable,Fin.cases_succ,Fin.cases_zero] using R.trans Tv'
    · change |dn k|≤knActualNativeObservableClockCost P*dt
      have read : |dn k|≤‖dn‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg dn)).1 le_rfl k
      exact read.trans (S.trans Sv)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_observable_clock_cost_nonnegative
#print axioms EMClassification.KNConverse.kn_actual_five_native_observables_speed_from_same_physical_cone
