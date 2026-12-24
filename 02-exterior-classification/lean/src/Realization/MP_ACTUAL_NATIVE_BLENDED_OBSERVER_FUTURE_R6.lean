import TOD2_REALIZATION_MP_ACTUAL_SAME_NATIVE_COLLAR_BLENDED_OBSERVER_R4
import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_WIDTHS_AND_CAUSAL_PRICES_R2
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_PRODUCT_NATIVE_CONE_AND_ROOT_R8
import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2

/-! The physical blended native observer keeps the original
true cone everywhere, including the actual horizon and the
negative side, where it is literally the old signed observer. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_blended_signed_observer_keeps_the_same_full_future_cone
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (i:Fin k) :
    let U:=knSignedOpenRadial (-(B.width i)) (B.width i)
    let X:=MPActualSignedCollar (B.width i)
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=mpActualSignedProductMetric U P i 1
    let V:=originalMPNativeCollarBlendedObserver (B.width i) (B.clock i)
    let N:=mpActualNativeSignedObserver (-(B.width i)) (B.width i) 1 (B.clock i) (by norm_num)
    (∀x:X,g x (V x) (V x)<0)∧
    (∀x:X,∀u:TVec x,FutureCausal g V x u↔FutureCausal g N x u)∧
    (∀x:X,∀u:TVec x,0<x.2.1.val→
      let T:=mpActualNativeStationaryGenerator U
      FutureCausal g V x u↔FutureCausal g T x u) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=mpActualSignedProductMetric U P i 1
  let V:=originalMPNativeCollarBlendedObserver (B.width i) (B.clock i)
  let N:=mpActualNativeSignedObserver (-(B.width i)) (B.width i) 1 (B.clock i) (by norm_num)
  let T:=mpActualNativeStationaryGenerator U
  change (∀x:X,g x (V x) (V x)<0)∧
    (∀x:X,∀u:TVec x,FutureCausal g V x u↔FutureCausal g N x u)∧
    (∀x:X,∀u:TVec x,0<x.2.1.val→(FutureCausal g V x u↔FutureCausal g T x u))
  have P0 := P.mp_actual_signed_product_same_Lorentz_field_has_original_future_cone
    i 1 (B.clock i) (B.width i) (by norm_num) (B.clock_pos i)
    (fun r m J=>(B.physicalRoom i r m J).2)
  have pos (x:X) (R:0<x.2.1.val) :
      g x (V x) (V x)<0∧
      (∀u:TVec x,FutureCausal g V x u↔FutureCausal g T x u)∧
      (∀u:TVec x,FutureCausal g N x u↔FutureCausal g T x u) := by
    have rW : |x.2.1.val|<B.width i:=abs_lt.mpr x.2.1.property
    have Den := ((B.physicalRoom i x.2.1.val x.2.2 rW).2.1).ne'
    obtain ⟨A,GA⟩:=P0.1 x
    have Nx := P0.2.2 x
    have T0 : g x (T x) (T x)<0 := by
      rw [(mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i 1 x _ _).1]
      rw [(mp_actual_native_T_is_continuous_and_has_same_true_time_column U).2 x]
      rw [P.mp_actual_ingoing_native_original_Killing_pairing]
      have J := div_ne_zero R.ne' Den
      simpa only [mul_one,mul_zero,add_zero] using neg_lt_zero.mpr (sq_pos_of_ne_zero J)
    let s:=originalMPNativeObserverBump (B.width i) x.2.1.val
    have Bnd := (mp_actual_original_observer_bump_pays_both_true_plateaux (B.width i) (B.width_pos i)).2.1
      x.2.1.val
    have Q := actual_lorentz_same_future_observers_can_be_interpolated (g x) A GA
      (T x) (N x) T0 Nx.1 Nx.2.1 s Bnd.1 Bnd.2
    have H := actual_lorentz_same_future_observers_can_be_interpolated (g x) A GA
      (T x) (N x) T0 Nx.1 Nx.2.1 1 zero_le_one le_rfl
    have E₁ : ((1-(1:ℝ)) • (T x:E)+(1:ℝ) • (N x:E))=(N x:E) := by
      rw [sub_self,zero_smul,one_smul,zero_add]
    have eqOne (u:TVec x) (u0:u≠0) (h:g x u u≤0):
        (g x u (N x)<0↔g x u (T x)<0) := by
      have h₁ := H.2 u u0 h
      have E₂ := congrArg (fun v:E=>g x u v) E₁
      exact ⟨fun h₀=>h₁.mp (E₂.trans_lt h₀),fun h₀=>E₂.symm.trans_lt (h₁.mpr h₀)⟩
    have nz (u:TVec x) (C:(g x u (T x)<0)∨(g x u (N x)<0)∨(g x u (V x)<0)) : u≠0 := by
      intro E₀
      rcases C with C|C|C <;> rw [E₀,map_zero,zero_apply] at C <;> exact (lt_irrefl (0:ℝ)) C
    refine ⟨Q.1,?_,?_⟩
    · intro u
      constructor
      · intro A₀
        exact ⟨A₀.1,(Q.2 u (nz u (Or.inr (Or.inr A₀.2))) A₀.1).mp A₀.2⟩
      · intro A₀
        exact ⟨A₀.1,(Q.2 u (nz u (Or.inl A₀.2)) A₀.1).mpr A₀.2⟩
    · intro u
      constructor
      · intro A₀
        have K:=eqOne u (nz u (Or.inr (Or.inl A₀.2))) A₀.1
        exact ⟨A₀.1,K.mp A₀.2⟩
      · intro A₀
        have K:=eqOne u (nz u (Or.inl A₀.2)) A₀.1
        exact ⟨A₀.1,K.mpr A₀.2⟩
  have nonpos (x:X) (R:x.2.1.val≤0) : V x=N x := by
    have b := (mp_actual_original_observer_bump_pays_both_true_plateaux (B.width i) (B.width_pos i)).2.2.1
      x.2.1.val (R.trans (div_nonneg (B.width_pos i).le (by norm_num)))
    change (1-originalMPNativeObserverBump (B.width i) x.2.1.val) • T x+
      originalMPNativeObserverBump (B.width i) x.2.1.val • N x=N x
    rw [b,sub_self,zero_smul,one_smul,zero_add]
  refine ⟨?_,?_,fun x u R=>(pos x R).2.1 u⟩
  · intro x
    by_cases R:0<x.2.1.val
    · exact (pos x R).1
    · rw [nonpos x (not_lt.mp R)]
      exact (P0.2.2 x).1
  · intro x u
    by_cases R:0<x.2.1.val
    · exact ((pos x R).2.1 u).trans ((pos x R).2.2 u).symm
    · unfold FutureCausal
      rw [nonpos x (not_lt.mp R)]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_blended_signed_observer_keeps_the_same_full_future_cone
