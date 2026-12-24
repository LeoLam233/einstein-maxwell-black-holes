import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

theorem actualOuter_same_constant_has_pure_order_zero (c : ℝ) :
    actualOuterAllCartesianWeightedRates (fun _=>c) 0 actualOuterPureWeight := by
  intro I
  cases I with
  | nil =>
    refine ⟨1,le_rfl,|c|,abs_nonneg _,fun x _=>?_⟩
    simp only [restTrueCartesianIterated,List.length_nil,add_zero,actualOuterPureWeight,mul_one,pow_zero,div_one,le_refl]
  | cons i J =>
    have E : restTrueCartesianIterated (i::J) (fun _=>c)=(fun _=>0) := by
      induction J generalizing i with
      | nil =>
        funext x
        change fderiv ℝ (fun _ : SpaceModel=>c) x (endUnitAxis i)=0
        simp
      | cons j J H =>
        change graphDir (endUnitAxis i) (restTrueCartesianIterated (j::J) (fun _=>c))=_
        rw [H j]
        funext x
        change fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) x (endUnitAxis i)=0
        simp
    exact ⟨1,le_rfl,0,le_rfl,fun x _=>by rw [E,abs_zero,zero_mul,zero_div]⟩

theorem actualOuter_same_pure_weight_can_weaken_order
    (f : SpaceModel→ℝ) (j k : ℕ) (jk : j≤k)
    (F : actualOuterAllCartesianWeightedRates f k actualOuterPureWeight) :
    actualOuterAllCartesianWeightedRates f j actualOuterPureWeight := by
  intro I
  obtain ⟨R,R1,A,A0,B⟩ := F I
  refine ⟨R,R1,A,A0,fun x X=>?_⟩
  have X1 : 1≤‖x‖ := R1.trans X.le
  have p : 0<‖x‖^(I.length+j) := pow_pos (zero_lt_one.trans_le X1) _
  exact (B x X).trans (div_le_div_of_nonneg_left (by simpa only [actualOuterPureWeight,mul_one] using A0)
    p (pow_le_pow_right₀ X1 (Nat.add_le_add_left jk _)))

theorem actualOuter_same_pure_log_word_rates_multiply
    (R : ℝ) (f g : SpaceModel→ℝ) (j k : ℕ)
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (G : ContDiffOn ℝ ∞ g (restActualExteriorOpen R))
    (P : actualOuterAllCartesianWeightedRates f j actualOuterPureWeight)
    (Q : actualOuterAllCartesianWeightedRates g k actualOuterLogWeight) :
    actualOuterAllCartesianWeightedRates (fun x=>f x*g x) (j+k) actualOuterLogWeight := by
  simpa only [actualOuterPureWeight,one_mul] using
    actualOuter_same_all_cartesian_weighted_rates_multiply R f g j k actualOuterPureWeight
      actualOuterLogWeight F G P Q

theorem actualOuter_same_pure_word_rates_multiply
    (R : ℝ) (f g : SpaceModel→ℝ) (j k : ℕ)
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (G : ContDiffOn ℝ ∞ g (restActualExteriorOpen R))
    (P : actualOuterAllCartesianWeightedRates f j actualOuterPureWeight)
    (Q : actualOuterAllCartesianWeightedRates g k actualOuterPureWeight) :
    actualOuterAllCartesianWeightedRates (fun x=>f x*g x) (j+k) actualOuterPureWeight := by
  have M := actualOuter_same_all_cartesian_weighted_rates_multiply R f g j k actualOuterPureWeight
    actualOuterPureWeight F G P Q
  change actualOuterAllCartesianWeightedRates (fun x=>f x*g x) (j+k) (fun _=>(1:ℝ)*1) at M
  change actualOuterAllCartesianWeightedRates (fun x=>f x*g x) (j+k) (fun _=>1)
  simpa only [one_mul] using M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_constant_has_pure_order_zero
#print axioms EMClassification.Tod4.actualOuter_same_pure_weight_can_weaken_order
#print axioms EMClassification.Tod4.actualOuter_same_pure_log_word_rates_multiply
#print axioms EMClassification.Tod4.actualOuter_same_pure_word_rates_multiply

