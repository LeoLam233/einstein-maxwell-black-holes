import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_ALL_WEIGHTED_RATE_LEIBNIZ_R3
import TOD4_GRAPH_ACTUAL_OUTER_SAME_PURE_MONOPOLE_ALL_PHYSICAL_CARTESIAN_RATES_R2

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

def actualOuterLogWeight (x : SpaceModel) : ℝ := 1+Real.log ‖x‖
def actualOuterPureWeight (_x : SpaceModel) : ℝ := 1

theorem actualOuter_same_weighted_word_rate_congr_on_end
    (R : ℝ) (f g : SpaceModel→ℝ) (k : ℕ) (W : SpaceModel→ℝ)
    (E : EqOn f g (restActualExteriorOpen R)) (F : actualOuterAllCartesianWeightedRates f k W) :
    actualOuterAllCartesianWeightedRates g k W := by
  intro I
  exact actualOuter_same_cartesian_weighted_price_eventually_congr _ _ _ _ R
    (rest_actual_repeated_Cartesian_congr_open (restActualExteriorOpen R)
      (rest_actual_exterior_isOpen R) f g E I) (F I)

theorem actualOuter_same_weighted_word_rate_add_on_end
    (R : ℝ) (f g : SpaceModel→ℝ) (k : ℕ) (W : SpaceModel→ℝ)
    (FS : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (GS : ContDiffOn ℝ ∞ g (restActualExteriorOpen R))
    (F : actualOuterAllCartesianWeightedRates f k W) (G : actualOuterAllCartesianWeightedRates g k W) :
    actualOuterAllCartesianWeightedRates (fun x=>f x+g x) k W := by
  intro I
  have E := rest_actual_repeated_Cartesian_add_open (restActualExteriorOpen R)
    (rest_actual_exterior_isOpen R) f g FS GS I
  exact actualOuter_same_cartesian_weighted_price_eventually_congr _ _ _ _ R E.symm
    (actualOuter_same_cartesian_weighted_price_add _ _ _ _ (F I) (G I))

theorem actualOuter_same_weighted_word_rate_zero (k : ℕ) (W : SpaceModel→ℝ) :
    actualOuterAllCartesianWeightedRates (fun _=>0) k W := by
  intro I
  have z : restTrueCartesianIterated I (fun _=>0)=(fun _=>0) := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      rw [restTrueCartesianIterated,ih]
      funext x
      change fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) x (endUnitAxis i)=0
      simp
  exact ⟨1,le_rfl,0,le_rfl,fun x _=>by rw [z,abs_zero,zero_mul,zero_div]⟩

theorem actualOuter_same_weighted_word_rate_finite_sum_on_end
    {ι : Type*} (R : ℝ) (J : Finset ι) (f : ι→SpaceModel→ℝ) (k : ℕ) (W : SpaceModel→ℝ)
    (S : ∀ i∈J,ContDiffOn ℝ ∞ (f i) (restActualExteriorOpen R))
    (F : ∀ i∈J,actualOuterAllCartesianWeightedRates (f i) k W) :
    actualOuterAllCartesianWeightedRates (fun x=>∑ i∈J,f i x) k W := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using actualOuter_same_weighted_word_rate_zero k W
  | insert i J iJ ih =>
      simp only [Finset.sum_insert iJ]
      apply actualOuter_same_weighted_word_rate_add_on_end R _ _ k W
      · exact S i (Finset.mem_insert_self _ _)
      · exact ContDiffOn.sum (fun a A=>S a (Finset.mem_insert_of_mem A))
      · exact F i (Finset.mem_insert_self _ _)
      · exact ih (fun a A=>S a (Finset.mem_insert_of_mem A)) fun a A=>F a (Finset.mem_insert_of_mem A)

theorem actualOuter_same_pure_weight_can_pay_log_at_same_order
    (f : SpaceModel→ℝ) (k : ℕ) (F : actualOuterAllCartesianWeightedRates f k actualOuterPureWeight) :
    actualOuterAllCartesianWeightedRates f k actualOuterLogWeight := by
  intro I
  obtain ⟨R,R1,A,A0,B⟩ := F I
  refine ⟨R,R1,A,A0,fun x X=>?_⟩
  have W : actualOuterPureWeight x≤actualOuterLogWeight x := by
    exact le_add_of_nonneg_right (Real.log_nonneg (R1.trans X.le))
  exact (B x X).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W A0)
    (pow_nonneg (norm_nonneg _) _))

theorem actualOuter_same_log_weight_can_pay_previous_pure_order
    (f : SpaceModel→ℝ) (k : ℕ) (F : actualOuterAllCartesianWeightedRates f (k+1) actualOuterLogWeight) :
    actualOuterAllCartesianWeightedRates f k actualOuterPureWeight := by
  intro I
  obtain ⟨R,R1,A,A0,B⟩ := F I
  refine ⟨R,R1,A,A0,fun x X=>?_⟩
  let r := ‖x‖
  have rp : 0<r := zero_lt_one.trans (R1.trans_lt X)
  have H := Real.log_le_sub_one_of_pos rp
  have W : actualOuterLogWeight x≤r := by
    change 1+Real.log r≤r
    linarith only [H]
  apply (B x X).trans
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W A0)
    (pow_nonneg rp.le _)).trans_eq (by
      change A*r/r^(I.length+(k+1))=A*1/r^(I.length+k)
      rw [show I.length+(k+1)=I.length+k+1 by omega,pow_succ,mul_one]
      field_simp [rp.ne'])

theorem actualOuter_same_remainder_log_rate_conversion
    (f : SpaceModel→ℝ) (k : ℕ) :
    actualOuterAllCartesianWeightedRates f k actualOuterLogWeight ↔
    ∀ I : List Ix3,restActualOrdinaryLogRate (restTrueCartesianIterated I f) (I.length+k) := by
  constructor
  · intro F I
    obtain ⟨R,_,A,A0,H⟩ := F I
    refine ⟨R,A,A0,fun x X=>?_⟩
    exact (H x X).trans_eq (by unfold actualOuterLogWeight; ring)
  · intro F I
    obtain ⟨R,A,A0,H⟩ := F I
    refine ⟨max R 1,le_max_right _ _,A,A0,fun x X=>?_⟩
    exact (H x ((le_max_left _ _).trans_lt X)).trans_eq (by unfold actualOuterLogWeight; ring)

theorem actualOuter_same_pole_has_pure_all_word_rate (μ : ℝ) :
    actualOuterAllCartesianWeightedRates (restActualPureMonopole μ) 1 actualOuterPureWeight := by
  intro I
  obtain ⟨R,A,A0,H⟩ := actualOuter_same_radial_monopole_has_all_physical_pure_rates μ I
  refine ⟨max R 1,le_max_right _ _,A,A0,fun x X=>?_⟩
  simpa only [actualOuterPureWeight,mul_one] using H x ((le_max_left _ _).trans_lt X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_weighted_word_rate_finite_sum_on_end
#print axioms EMClassification.Tod4.actualOuter_same_pure_weight_can_pay_log_at_same_order
#print axioms EMClassification.Tod4.actualOuter_same_log_weight_can_pay_previous_pure_order
#print axioms EMClassification.Tod4.actualOuter_same_remainder_log_rate_conversion
#print axioms EMClassification.Tod4.actualOuter_same_pole_has_pure_all_word_rate

