import TOD4_GRAPH_ACTUAL_OUTER_SAME_CORRECTED_HARMONIC_TWIST_DIFFERENTIAL_FULL_LOG_WORDS_R5
import TOD4_GRAPH_ACTUAL_OUTER_SAME_COMPLEX_END_DATA_TO_TRUE_PRESSURE_FACTORS_R3

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton
noncomputable section

/-- The four real/imaginary slots of the same original Ernst U and
Maxwell Φ: the two Maxwell squares occur only in Re U, and the
physical corrected twist occurs only in Im U. -/
theorem actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ) (ψ : SpaceTimeModel→ℝ) (x : SpaceModel) :
    let E := fun y=>C.ernst ψ (restTimeWrittenSlice τ y)
    let U := actualWeakErnstU E x
    let Φ := C.complexPotential (restTimeWrittenSlice τ x)
    let a := C.state τ (.inr false) x
    let b := C.state τ (.inr true) x
    U.re=(C.state τ (.inl (0,0)) x+a*a+b*b)/2 ∧
      U.im=-(ψ (restTimeWrittenSlice τ x))/2 ∧ Φ.re=a ∧ Φ.im=b := by
  intro E U Φ a b
  have E_r : (E x).re=1-C.state τ (.inl (0,0)) x-a^2-b^2 := by
    unfold E RestActualStationaryChart.ernst
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    simp [a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
      originalRestFlatMetric,Matrix.diagonal_apply]
  have E_i : (E x).im=ψ (restTimeWrittenSlice τ x) := by
    unfold E RestActualStationaryChart.ernst
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,Complex.ofReal_re,zero_add]
  have Ueq : U=(1-E x)*(((2:ℝ)⁻¹:ℝ):ℂ) := by
    unfold U actualWeakErnstU
    rw [div_eq_mul_inv,Complex.ofReal_inv]
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [Ueq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re,Complex.one_re,E_r]
    ring
  · rw [Ueq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.sub_im,Complex.one_im,E_i,zero_sub]
    ring
  · simp [Φ,a,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,RestActualStationaryChart.potential]
  · simp [Φ,b,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,RestActualStationaryChart.potential]

set_option maxHeartbeats 1450000 in
/-- The same original U,Φ have their own log remainders at every
Cartesian order. No bound asserting b or Re P−r is uniformly
bounded is used; the original permitted one logarithm is retained. -/
theorem actualOuter_same_physical_U_Phi_four_full_log_monopole_slots
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (twist : SpaceTimeModel→ℝ) (T : ℝ)
    (PS : ContDiffOn ℝ ∞ (fun x=>twist (restTimeWrittenSlice τ x)) (restActualExteriorOpen T))
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (ψL : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>twist (restTimeWrittenSlice τ x))) (I.length+2)) :
    let U := actualWeakErnstU (fun x=>C.ernst twist (restTimeWrittenSlice τ x))
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let m := L.coefficient (.inl (0,0))/2
    let β := (L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ)
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(U x).re-restActualPureMonopole m x)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate (restTrueCartesianIterated I (fun x=>(U x).im)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(Φ x).re-restActualPureMonopole β.re x)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(Φ x).im-restActualPureMonopole β.im x)) (I.length+2)) := by
  intro U Φ m β
  let R := max (max S 1) T
  let O := restActualExteriorOpen R
  let g := C.state τ (Sum.inl (0,0))
  let a := C.state τ (Sum.inr false)
  let b := C.state τ (Sum.inr true)
  let ψ := fun x=>twist (restTimeWrittenSlice τ x)
  let w := restActualCriticalRemainder L (Sum.inl (0,0))
  have tail' (x : SpaceModel) (X : x∈O) : restTimeWrittenSlice τ x∈V := tail x (((le_max_left S 1).trans (le_max_left (max S 1) T)).trans_lt X)
  have GS : ContDiffOn ℝ ∞ g O := rest_original_stationary_state_smooth C τ _ O tail'
  have AS : ContDiffOn ℝ ∞ a O := rest_original_stationary_state_smooth C τ _ O tail'
  have BS : ContDiffOn ℝ ∞ b O := rest_original_stationary_state_smooth C τ _ O tail'
  have ψS : ContDiffOn ℝ ∞ ψ O := PS.mono (fun _ X=>(le_max_right (max S 1) T).trans_lt X)
  have PS : ContDiffOn ℝ ∞ (restActualPureMonopole (L.coefficient (.inl (0,0)))) O := fun x X=>
    (rest_actual_pole_smooth_on_nonzero _ x (norm_pos_iff.mp
      (zero_lt_one.trans (((le_max_right S 1).trans (le_max_left (max S 1) T)).trans_lt X)))).contDiffWithinAt
  have WS : ContDiffOn ℝ ∞ w O := GS.sub PS
  have W : actualOuterAllCartesianWeightedRates w 2 actualOuterLogWeight :=
    (actualOuter_same_remainder_log_rate_conversion _ _).mpr
      (rest_actual_same_critical_field_has_full_log_expansion L tail _)
  have q := (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1
  have A := actualOuter_same_pure_word_rates_multiply R a a 1 1 AS AS (q (.inr false)) (q (.inr false))
  have B := actualOuter_same_pure_word_rates_multiply R b b 1 1 BS BS (q (.inr true)) (q (.inr true))
  have A' := actualOuter_same_pure_weight_can_pay_log_at_same_order _ 2 A
  have B' := actualOuter_same_pure_weight_can_pay_log_at_same_order _ 2 B
  let W₂ := fun x=>w x+a x*a x+b x*b x
  have W₂S : ContDiffOn ℝ ∞ W₂ O := (WS.add (AS.mul AS)).add (BS.mul BS)
  have W₂L : actualOuterAllCartesianWeightedRates W₂ 2 actualOuterLogWeight :=
    actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 _ (WS.add (AS.mul AS)) (BS.mul BS)
      (actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 _ WS (AS.mul AS) W A') B'
  have μr : β.re=L.coefficient (.inr false) := by simp [β]
  have μi : β.im=L.coefficient (.inr true) := by simp [β]
  refine ⟨?_,?_,?_,?_⟩
  · apply (actualOuter_same_remainder_log_rate_conversion _ _).mp
    refine actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>(1/2:ℝ)*W₂ x) _ 2 _ ?_ ?_
    · intro x _
      change (1/2:ℝ)*W₂ x=(actualWeakErnstU (fun y=>C.ernst twist (restTimeWrittenSlice τ y)) x).re-restActualPureMonopole m x
      rw [(actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities C τ twist x).1]
      change (1/2:ℝ)*((g x-L.coefficient (.inl (0,0))*‖x‖⁻¹)+a x*a x+b x*b x)=
        (g x+a x*a x+b x*b x)/2-(L.coefficient (.inl (0,0))/2)*‖x‖⁻¹
      ring
    · exact actualOuter_same_pure_log_word_rates_multiply R _ _ 0 2 contDiffOn_const W₂S
        (actualOuter_same_constant_has_pure_order_zero (1/2)) W₂L
  · apply (actualOuter_same_remainder_log_rate_conversion _ _).mp
    refine actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>(-1/2:ℝ)*ψ x) _ 2 _ ?_ ?_
    · intro x _
      change (-1/2:ℝ)*ψ x=(actualWeakErnstU (fun y=>C.ernst twist (restTimeWrittenSlice τ y)) x).im
      rw [(actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities C τ twist x).2.1]
      change (-1/2:ℝ)*ψ x=-ψ x/2
      ring
    · exact actualOuter_same_pure_log_word_rates_multiply R _ _ 0 2 contDiffOn_const ψS
        (actualOuter_same_constant_has_pure_order_zero (-1/2))
        ((actualOuter_same_remainder_log_rate_conversion _ _).mpr ψL)
  · have E : (fun x=>(Φ x).re-restActualPureMonopole β.re x)=restActualCriticalRemainder L (.inr false) := by
      funext x
      rw [(actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities C τ twist x).2.2.1,μr]
      rfl
    rw [E]
    exact rest_actual_same_critical_field_has_full_log_expansion L tail _
  · have E : (fun x=>(Φ x).im-restActualPureMonopole β.im x)=restActualCriticalRemainder L (.inr true) := by
      funext x
      rw [(actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities C τ twist x).2.2.2,μi]
      rfl
    rw [E]
    exact rest_actual_same_critical_field_has_full_log_expansion L tail _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_original_ernst_U_and_Maxwell_native_four_real_slot_identities
#print axioms EMClassification.Tod4.actualOuter_same_physical_U_Phi_four_full_log_monopole_slots
