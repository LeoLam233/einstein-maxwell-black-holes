import TOD4_TOD5_S1_ACTUAL_ONE_COMPACT_TRUE_TIMELIKE_VERTICAL_PRICE_CONTROLS_THE_WEAK_AND_STRICT_PHYSICAL_HEIGHT_JETS_R8
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_UNIT_PRODUCT_PAYS_THE_FULL_BILINEAR_OPERATOR_NORM_FROM_PHYSICAL_EVALUATIONS_R2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One compact native room controls every spacelike graph
jet and every weak (possibly null) contact jet that occurs
inside it. Both prices are obtained from the same physical
metric, not from norms of derivatives postulated independently
on the old cut and the two endpoint graphs. -/
theorem actualS1_the_same_compact_physical_room_puts_one_slope_price_from_its_true_unit_form_evaluations
    {A : Type*} [TopologicalSpace A] (K : Set A) (Kc : IsCompact K)
    (g : A→(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (gc : ContinuousOn g K)
    (t : ∀ x∈K,g x (1,0) (1,0)<0)
    (sy : ∀ x∈K,∀ a b,g x a b=g x b a) :
    ∃ C≥0,∀ x∈K,∀ s : E→L[ℝ]ℝ,(∀ v,0≤g x (s v,v) (s v,v))→‖s‖≤C := by
  let e : ℝ×E := (1,0)
  have ev : ContinuousOn (fun x=>-(g x e e)) K :=
    ((gc.clm_apply continuousOn_const).clm_apply continuousOn_const).neg
  obtain ⟨l,l₀,L⟩ := Kc.exists_forall_le' ev (fun x X=>neg_pos.mpr (t x X))
  obtain ⟨M,M₀,B⟩ := actualS1_compact_true_unit_pair_tests_pay_uniform_original_bilinear_operator_norm K Kc g gc
  refine ⟨max 1 (3*M/l),zero_le_one.trans (le_max_left _ _),?_⟩
  intro x X s q
  have T : g x (1,0) (1,0)≤ -l := by
    have Q := L x X
    change l≤ -(g x (1,0) (1,0)) at Q
    linarith only [Q]
  exact actualS1_the_true_timelike_axis_and_physical_metric_pay_their_own_spacelike_height_slope_bound
    (g x) (sy x X) l M l₀ M₀ (B x X) T s q

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_compact_physical_room_puts_one_slope_price_from_its_true_unit_form_evaluations
