import TOD4_TOD5_GRAPH_ACTUAL_FIXED_SMOOTH_FACTORS_PRESERVE_EVERY_TRUE_SCALED_GAUSSIAN_WORD_AT_LINEAR_ORDER_R3
import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_NATIVE_WORD_FIRST_CHAIN_READ_USES_THE_SAME_PHYSICAL_COROTATING_COLUMNS_R3
namespace EMClassification.Tod4
open Set Function Filter Topology WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualNHPricedNativeWordError (K : Set SpaceTimeModel) (w : ℝ→ℝ)
    (u : ℝ→SpaceTimeModel→ℝ) : Prop :=
  ∀ I : List Ix4,∃ C≥0,∀ ε∈Ioo (0:ℝ) 1,∀ z∈K,|gncActualOrdinaryWord I (u ε) z|≤C*w ε

set_option maxHeartbeats 10000000 in
/-- Uniform honest word bounds for a moving multiplier are
enough to preserve the original weight in every product word.
The multiplier can be a periodically rotating chart column;
it need not be independent of ε. Both w=1 and w=ε are used. -/
theorem actualNH_multiplication_by_a_uniform_true_scaled_native_factor_preserves_the_same_original_error_weight
    (U K : Set SpaceTimeModel) (UO : IsOpen U) (KU : K⊆U) (w : ℝ→ℝ)
    (f u : ℝ→SpaceTimeModel→ℝ)
    (FS : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (f ε) U)
    (US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) U)
    (FR : ActualNHPricedNativeWordError K (fun _=>1) f)
    (UR : ActualNHPricedNativeWordError K w u) :
    ActualNHPricedNativeWordError K w (fun ε=>f ε*u ε) := by
  have shift (u : ℝ→SpaceTimeModel→ℝ) (w : ℝ→ℝ) (i : Ix4) (R : ActualNHPricedNativeWordError K w u) :
      ActualNHPricedNativeWordError K w (fun ε=>gncActualOrdinaryWord [i] (u ε)) := by
    intro J
    obtain ⟨B,B₀,E⟩ := R (J++[i])
    refine ⟨B,B₀,fun ε e x X=>?_⟩
    rw [←actualNH_native_word_compose_append J [i] (u ε)]
    exact E ε e x X
  have go (L : List Ix4) : ∀ (f u : ℝ→SpaceTimeModel→ℝ)
      (_FS : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (f ε) U)
      (_US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) U),
      ActualNHPricedNativeWordError K (fun _=>1) f→ActualNHPricedNativeWordError K w u→
      ∃ C≥0,∀ ε∈Ioo (0:ℝ) 1,∀ x∈K,|gncActualOrdinaryWord L.reverse (f ε*u ε) x|≤C*w ε := by
    induction L with
    | nil =>
      intro f u FS US FR UR
      obtain ⟨A,A₀,AB⟩ := FR []
      obtain ⟨B,B₀,BR⟩ := UR []
      refine ⟨A*B,mul_nonneg A₀ B₀,?_⟩
      intro ε E x X
      have up : |f ε x|≤A := by simpa only [gncActualOrdinaryWord,mul_one] using AB ε E x X
      change |f ε x*u ε x|≤_
      rw [abs_mul,mul_assoc]
      exact mul_le_mul up (BR ε E x X) (abs_nonneg _) A₀
    | cons i L ih =>
      intro f u FS US FR UR
      let fa (ε : ℝ) := gncActualOrdinaryWord [i] (f ε)
      let ua (ε : ℝ) := gncActualOrdinaryWord [i] (u ε)
      have faS (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) :=
        actualNH_native_word_is_smooth_on_the_same_open_room U UO (f ε) (FS ε E) [i]
      have uaS (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) :=
        actualNH_native_word_is_smooth_on_the_same_open_room U UO (u ε) (US ε E) [i]
      obtain ⟨A,A₀,AB⟩ := ih fa u faS US (shift f (fun _=>1) i FR) UR
      obtain ⟨B,B₀,BB⟩ := ih f ua FS uaS FR (shift u w i UR)
      refine ⟨A+B,add_nonneg A₀ B₀,?_⟩
      intro ε E x X
      have exactFirst : EqOn (gncActualOrdinaryWord [i] (f ε*u ε)) (fa ε*u ε+f ε*ua ε) U :=
        fun z Z=>actualNH_one_true_native_word_of_a_weighted_scalar_product_reads_both_physical_derivatives
          (f ε) (u ε) z (((FS ε E).contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp))
            (((US ε E).contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp)) i
      rw [List.reverse_cons,actualNH_native_word_compose_append]
      rw [actualNH_native_word_agrees_on_the_same_open_room U UO L.reverse _ _ exactFirst (KU X)]
      rw [actualNH_native_word_add_two_smooth_pieces U UO L.reverse (fa ε*u ε) (f ε*ua ε)
        ((faS ε E).mul (US ε E)) ((FS ε E).mul (uaS ε E)) (KU X)]
      exact (abs_add_le _ _).trans ((add_le_add (AB ε E x X) (BB ε E x X)).trans_eq (by ring))
  intro I
  simpa only [List.reverse_reverse] using go I.reverse f u FS US FR UR

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_multiplication_by_a_uniform_true_scaled_native_factor_preserves_the_same_original_error_weight
