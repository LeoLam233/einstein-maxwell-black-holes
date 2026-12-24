import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_ALL_ORDER_COMPACT_CHAIN_R4
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function Metric
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- On the same actual convex pressure room the derivative price of
order k+1 controls the k-th physical tensor and each genuine fixed slot.
This is the native, joint x/p estimate needed before inserting the
possibly only Hölder true graph slope. -/
theorem actualOuter_native_iterated_pressure_tensor_and_slots_lipschitz_on_same_room
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (O : Set E) (Oo : IsOpen O) (Oc : Convex ℝ O)
    (fc : ContDiffOn ℝ ∞ f O) (k : ℕ) (B : ℝ) (_B0 : 0≤B)
    (price : ∀ x∈O,‖iteratedFDeriv ℝ (k+1) f x‖≤B) :
    (∀ x∈O,∀ y∈O,‖iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y‖≤B*‖x-y‖) ∧
    ∀ (v : Fin k→E) (x : E),x∈O→∀ y∈O,
      ‖iteratedFDeriv ℝ k f x v-iteratedFDeriv ℝ k f y v‖≤B*‖x-y‖*(∏ j,‖v j‖) := by
  have D (x : E) (X : x∈O) : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x := by
    have C : ContDiffAt ℝ (k+1:ℕ) f x := (fc.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
    exact C.differentiableAt_iteratedFDeriv (Nat.cast_lt.2 k.lt_succ_self)
  have J (x : E) (X : x∈O) : ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖≤B := by
    rw [norm_fderiv_iteratedFDeriv]
    exact price x X
  have T (x : E) (X : x∈O) (y : E) (Y : y∈O) :
      ‖iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y‖≤B*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le D J Oc Y X
  refine ⟨T,fun v x X y Y=>?_⟩
  change ‖(iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y) v‖≤_
  exact ((iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (T x X y Y) (by positivity))

/-- In particular the actual fderiv slots of the same pressure have
one joint Lipschitz coefficient, with the true slope or horizontal
velocity fixed in the slot. -/
theorem actualOuter_native_pressure_fderiv_slots_lipschitz_from_true_second_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (O : Set E) (Oo : IsOpen O) (Oc : Convex ℝ O)
    (fc : ContDiffOn ℝ ∞ f O) (B : ℝ) (B0 : 0≤B)
    (price : ∀ x∈O,‖iteratedFDeriv ℝ 2 f x‖≤B) :
    ∀ (v x : E),x∈O→∀ y∈O,
      ‖fderiv ℝ f x v-fderiv ℝ f y v‖≤B*‖x-y‖*‖v‖ := by
  intro v x X y Y
  have T := (actualOuter_native_iterated_pressure_tensor_and_slots_lipschitz_on_same_room
    f O Oo Oc fc 1 B B0 price).2 (fun _=>v) x X y Y
  simpa only [iteratedFDeriv_one_apply,Fin.prod_univ_one] using T

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_iterated_pressure_tensor_and_slots_lipschitz_on_same_room
#print axioms EMClassification.Tod4.actualOuter_native_pressure_fderiv_slots_lipschitz_from_true_second_jet
