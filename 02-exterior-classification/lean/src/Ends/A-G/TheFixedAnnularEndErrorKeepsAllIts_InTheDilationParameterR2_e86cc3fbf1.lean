import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FIXED_RATIO_METRIC_PULLBACK_PAYS_EVERY_SCALED_WORD_WITH_ITS_ACTUAL_JACOBIAN_R6
import TOD4_TOD5_GRAPH_ACTUAL_COMPACT_REAL_CIRCLE_PHASES_PAY_UNIFORM_TRUE_NATIVE_WORDS_WITHOUT_DIFFERENTIATING_LOG_SCALE_R5
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "E" => SpaceTimeModel

/-- The spatial map is allowed to change with the scale. In the physical
application its value contains a compact representative of minus log scale,
which generally has no scale limit. All differentiation remains in the four
original physical chart coordinates. -/
theorem the_same_linear_error_of_all_physical_gaussian_words_survives_uniform_material_angular_recuts_of_a_scaled_annulus
 (P:ℝ→E→E)(U V K L:Set E)(UO:IsOpen U)(VO:IsOpen V)(KU:K⊆U)
 (PM:∀ε∈Ioo (0:ℝ) 1,MapsTo (P ε) U V)(PK:∀ε∈Ioo (0:ℝ) 1,MapsTo (P ε) K L)
 (PS:∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (P ε) U)
 (prices:∀i j:Ix4,ActualNHPricedNativeWordError K (fun _=>1) (fun ε=>actualNHNativeTransitionColumn (P ε) i j))
 (a u:ℝ→E→ℝ)(AS:∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (a ε) U)
 (AR:ActualNHPricedNativeWordError K (fun _=>1) a)
 (US:∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) V)(R:ActualNHLinearNativeWordError L u):
 ActualNHLinearNativeWordError K (fun ε=>a ε*(u ε ∘ P ε)):=by
  classical
  have shift (v:ℝ→E→ℝ)(i:Ix4)(M:ActualNHPricedNativeWordError K (fun _=>1) v):
      ActualNHPricedNativeWordError K (fun _=>1) (fun ε=>gncActualOrdinaryWord [i] (v ε)):=by
    intro J
    obtain ⟨B,B₀,acc⟩:=M (J++[i])
    refine ⟨B,B₀,fun ε ep x hx=>?_⟩
    rw [←actualNH_native_word_compose_append J [i] (v ε)]
    exact acc ε ep x hx
  have go (I : List Ix4) : ∀ (a : ℝ→E→ℝ) (_AS : ∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (a ε) U)
      (_AR:ActualNHPricedNativeWordError K (fun _=>1) a)
      (u : ℝ→E→ℝ) (_US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) V),
      ActualNHLinearNativeWordError L u →
      ∃ B≥0,∀ ε∈Ioo (0:ℝ) 1,∀ x∈K,|gncActualOrdinaryWord I.reverse (a ε*(u ε∘P ε)) x|≤B*ε := by
    induction I with
    | nil =>
      intro a AS AR u US rate
      obtain ⟨A,A₀,AB⟩ := AR []
      obtain ⟨B,B₀,BP⟩ := rate []
      refine ⟨A * B,mul_nonneg A₀ B₀,?_⟩
      intro ε ep x X
      have up : |a ε x|≤A := (AB ε ep x X).trans (le_of_eq (mul_one _))
      change |a ε x*u ε (P ε x)|≤_
      rw [abs_mul,mul_assoc]
      exact mul_le_mul up (BP ε ep (P ε x) (PK ε ep X)) (abs_nonneg _) A₀
    | cons i I ih =>
      intro a AS AR u US rate
      let b (ε:ℝ) := gncActualOrdinaryWord [i] (a ε)
      let a' (j : Ix4) (ε:ℝ) := a ε*actualNHNativeTransitionColumn (P ε) i j
      let u' (j : Ix4) (ε : ℝ) := gncActualOrdinaryWord [j] (u ε)
      have bS (ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1) := actualNH_native_word_is_smooth_on_the_same_open_room U UO (a ε) (AS ε ep) [i]
      have aS (j : Ix4)(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (a' j ε) U :=
        (AS ε ep).mul (actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room (P ε) U UO (PS ε ep) i j)
      have ar (j:Ix4):ActualNHPricedNativeWordError K (fun _=>1) (a' j):=
        actualNH_multiplication_by_a_uniform_true_scaled_native_factor_preserves_the_same_original_error_weight
        U K UO KU (fun _=>1) a (fun ε=>actualNHNativeTransitionColumn (P ε) i j) AS
        (fun ε ep=>actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room (P ε) U UO (PS ε ep) i j) AR (prices i j)
      have uS (j : Ix4) (ε : ℝ) (ep : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (u' j ε) V :=
        actualNH_native_word_is_smooth_on_the_same_open_room V VO (u ε) (US ε ep) [j]
      have uR (j : Ix4) : ActualNHLinearNativeWordError L (u' j) := by
        intro W
        obtain ⟨B,B₀,Z⟩ := rate (W++[j])
        refine ⟨B,B₀,fun ε ep x X=>?_⟩
        rw [←actualNH_native_word_compose_append W [j] (u ε)]
        exact Z ε ep x X
      obtain ⟨A,A₀,AB⟩ := ih b bS (shift a i AR) u US rate
      have each (j : Ix4) := ih (a' j) (aS j) (ar j) (u' j) (uS j) (uR j)
      choose B B₀ bounds using each
      let M := A+∑ j : Ix4,B j
      have M₀ : 0≤M := add_nonneg A₀ (Finset.sum_nonneg (fun j _=>B₀ j))
      refine ⟨M,M₀,?_⟩
      intro ε ep x X
      let w (j : Ix4) := a' j ε*(u' j ε∘P ε)
      let g := b ε*(u ε∘P ε)
      let h : SpaceTimeModel→ℝ := fun x=>∑ j : Ix4,w j x
      have gS : ContDiffOn ℝ ∞ g U := (bS ε ep).mul ((US ε ep).comp (PS ε ep) (PM ε ep))
      have wS (j : Ix4) : ContDiffOn ℝ ∞ (w j) U := (aS j ε ep).mul ((uS j ε ep).comp (PS ε ep) (PM ε ep))
      have hS : ContDiffOn ℝ ∞ h U := by
        have Q (s : Finset Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ j∈s,w j z) U := by
          induction s using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=U))
          | @insert j s J ih =>
            simp only [Finset.sum_insert J]
            exact (wS j).add ih
        exact Q Finset.univ
      have exactFirst : EqOn (gncActualOrdinaryWord [i] (a ε*(u ε∘P ε))) (g+h) U := by
        intro z Z
        exact actualNH_the_true_product_chain_rule_in_the_fixed_ratio_scaled_chart_keeps_its_own_time_and_space_terms
          (P ε) (u ε) (a ε) z (((PS ε ep).contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp))
          (((US ε ep).contDiffAt (VO.mem_nhds (PM ε ep Z))).differentiableAt (by simp))
          (((AS ε ep).contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp)) i
      rw [List.reverse_cons,actualNH_native_word_compose_append]
      rw [actualNH_native_word_agrees_on_the_same_open_room U UO I.reverse _ _ exactFirst (KU X)]
      rw [actualNH_native_word_add_two_smooth_pieces U UO I.reverse g h gS hS (KU X)]
      change |gncActualOrdinaryWord I.reverse g x+
        gncActualOrdinaryWord I.reverse (fun z=>∑ j : Ix4,w j z) x|≤M*ε
      rw [actualNH_native_word_finite_sum_on_its_own_open_room U UO I.reverse Finset.univ w (fun j _=>wS j) (KU X)]
      calc
        _≤|gncActualOrdinaryWord I.reverse g x|+|∑ j : Ix4,gncActualOrdinaryWord I.reverse (w j) x| := abs_add_le _ _
        _≤A*ε+∑ j : Ix4,B j*ε := add_le_add (AB ε ep x X)
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>bounds j ε ep x X)))
        _=M*ε := by simp only [M,add_mul,Finset.sum_mul]
  intro I
  simpa only [List.reverse_reverse] using go I.reverse a AS AR u US R

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_linear_error_of_all_physical_gaussian_words_survives_uniform_material_angular_recuts_of_a_scaled_annulus
