import C30RSeatSpin.OriginalPhysicalOneCommonSmoothCoefficientOnItsGradedNativeADMSlotsOwnsItsTrueWeightedCartesianJetsR2
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import C30RTod5TheSameOriginalOpticalAnnuliHaveAllFiniteJetsAfterOneFixedTrueTailBeforeChoosingAWord

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

def c30rTod5TruePhysicalLogSquareWeight (x:V):ℝ:=actualOuterLogWeight x^2

theorem c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight
    (f W U:V→ℝ)(k:ℕ)(h:actualOuterAllCartesianWeightedRates f k W)
    (p:∀x:V,1≤‖x‖→W x≤U x):
    actualOuterAllCartesianWeightedRates f k U:=by
  intro I
  obtain ⟨T,T1,A,A0,G⟩:=h I
  refine ⟨T,T1,A,A0,fun x hx=>(G x hx).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (p x (T1.trans hx.le)) A0)
    (pow_nonneg (norm_nonneg _) _)

theorem c30rTod5_the_same_native_weight_can_weaken_its_independent_radial_order
    (f W:V→ℝ)(k j:ℕ)(kj:k≤j)(h:actualOuterAllCartesianWeightedRates f j W)
    (p:∀x:V,1≤‖x‖→0≤W x):
    actualOuterAllCartesianWeightedRates f k W:=by
  intro I
  obtain ⟨T,T1,A,A0,G⟩:=h I
  refine ⟨T,T1,A,A0,fun x hx=>(G x hx).trans ?_⟩
  have r1:1≤‖x‖:=T1.trans hx.le
  exact div_le_div_of_nonneg_left (mul_nonneg A0 (p x r1))
    (pow_pos (zero_lt_one.trans_le r1) _) (pow_le_pow_right₀ r1 (Nat.add_le_add_left kj _))

theorem c30rTod5_the_lesser_log_square_weight_pays_the_previous_pure_order_after_one_true_tail
    (f:V→ℝ)(k:ℕ)(h:actualOuterAllCartesianWeightedRates f (k+1) c30rTod5TruePhysicalLogSquareWeight):
    actualOuterAllCartesianWeightedRates f k actualOuterPureWeight:=by
  obtain ⟨D,D0,_,tail⟩:=actualOuter_original_log_weight_has_sublinear_tail 2
  intro I
  obtain ⟨T,T1,A,A0,G⟩:=h I
  refine ⟨max T (max 1 (D^2)),T1.trans (le_max_left _ _),A,A0,fun x hx=>?_⟩
  have tx:T<‖x‖:=(le_max_left _ _).trans_lt hx
  have hg:=G x tx
  have r0:0<‖x‖:=zero_lt_one.trans (T1.trans_lt tx)
  have rb:max 1 (D^2)≤‖x‖:=(le_max_right _ _).trans hx.le
  have b:c30rTod5TruePhysicalLogSquareWeight x≤‖x‖:=(tail _ rb).2
  refine hg.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b A0)
    (pow_nonneg r0.le _)).trans_eq ?_)
  change A*‖x‖/‖x‖^(I.length+(k+1))=A*1/‖x‖^(I.length+k)
  rw [show I.length+(k+1)=I.length+k+1 by omega,pow_succ,mul_one]
  field_simp [r0.ne']

theorem c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    (f:V→ℝ)(Φ:ℝ→ℝ)(R δ C:ℝ)(R1:1≤R)(δp:0<δ)(C0:0≤C)
    (fs:ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (fr:actualOuterAllCartesianWeightedRates f 0 actualOuterPureWeight)
    (h:∀x:V,R<‖x‖→δ≤f x ∧ f x≤C)
    (sm:ContDiffOn ℝ ∞ Φ (Ioi 0)):
    ContDiffOn ℝ ∞ (Φ∘f) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (Φ∘f) 0 actualOuterPureWeight:=by
  let p:=fun (x:V)(_i:Unit)=>f x
  let q:(Unit→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj ()
  let Ω:=q ⁻¹' Ioi (0:ℝ)
  have Ωo:IsOpen Ω:=isOpen_Ioi.preimage q.continuous
  let K:=closedBall (0:Unit→ℝ) C∩{z | δ≤q z}
  have Kc:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const q.continuous)
  have Ko:K⊆Ω:=fun _ hz=>δp.trans_le hz.2
  have sΦ:ContDiffOn ℝ ∞ (Φ∘f) (restActualExteriorOpen R):=
    sm.comp fs (fun x hx=>δp.trans_le (h x hx).1)
  refine ⟨sΦ,?_⟩
  exact Tod3.C30RSeatFlux.the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
    p (fun _=>0) (Φ∘f) R R1 0 (fun _=>fs) (fun _=>fr) (Φ∘q) Ω K Ωo Kc Ko
    (sm.comp q.contDiff.contDiffOn (fun _ hx=>hx))
    (fun x hx=>by
      have hv:=h x hx
      refine ⟨?_,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        apply (pi_norm_le_iff_of_nonneg C0).2
        intro i
        change ‖‖x‖^(0:ℕ)*f x‖≤C
        rw [pow_zero,one_mul,Real.norm_eq_abs,abs_of_pos (δp.trans_le hv.1)]
        exact hv.2
      · change δ≤‖x‖^(0:ℕ)*f x
        rw [pow_zero,one_mul];exact hv.1)
    (fun x hx z hz=>by
      change Φ (‖x‖^(0:ℕ)*f z)=‖x‖^(0:ℕ)*Φ (f z)
      rw [pow_zero,one_mul,one_mul]) sΦ

#print axioms c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight
#print axioms c30rTod5_the_same_native_weight_can_weaken_its_independent_radial_order
#print axioms c30rTod5_the_lesser_log_square_weight_pays_the_previous_pure_order_after_one_true_tail
#print axioms c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
end
end EMClassification.Tod4
