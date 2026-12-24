import TOD4_TOD5_GRAPH_ACTUAL_FIXED_SMOOTH_FACTORS_PRESERVE_EVERY_TRUE_SCALED_GAUSSIAN_WORD_AT_LINEAR_ORDER_R3
import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_NATIVE_WORD_FIRST_CHAIN_READ_USES_THE_SAME_PHYSICAL_COROTATING_COLUMNS_R3

namespace EMClassification.Tod4
open Set Filter Function Topology WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_native_word_finite_sum_on_its_own_open_room
    {I : Type*} (U : Set SpaceTimeModel) (UO : IsOpen U) (W : List Ix4)
    (S : Finset I) (f : I→SpaceTimeModel→ℝ) (F : ∀ i∈S,ContDiffOn ℝ ∞ (f i) U) :
    EqOn (gncActualOrdinaryWord W (fun x=>∑ i∈S,f i x))
      (fun x=>∑ i∈S,gncActualOrdinaryWord W (f i) x) U := by
  classical
  have smooth (T : Finset I) (HT : T⊆S) :
      ContDiffOn ℝ ∞ (fun x=>∑ i∈T,f i x) U := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=U))
    | @insert i T it ih =>
      simp only [Finset.sum_insert it]
      exact (F i (HT (Finset.mem_insert_self _ _))).add
        (ih (fun j H=>HT (Finset.mem_insert_of_mem H)))
  have bySet (T : Finset I) (HT : T⊆S) :
      EqOn (gncActualOrdinaryWord W (fun x=>∑ i∈T,f i x))
        (fun x=>∑ i∈T,gncActualOrdinaryWord W (f i) x) U := by
    induction T using Finset.induction_on with
    | empty =>
      have z : gncActualOrdinaryWord W (fun _=>0)=fun _=>0 := by
        induction W with
        | nil => rfl
        | cons i W ih =>
          funext x
          change fderiv ℝ (gncActualOrdinaryWord W (fun _=>0)) x (eAxis i)=0
          rw [ih]
          simp
      intro x _
      simp only [Finset.sum_empty,z]
    | @insert i T it ih =>
      intro x X
      have TS : T⊆S := fun j J=>HT (Finset.mem_insert_of_mem J)
      simp only [Finset.sum_insert it]
      rw [show (fun x=>f i x+∑ j∈T,f j x)=f i+(fun x=>∑ j∈T,f j x) from rfl]
      rw [actualNH_native_word_add_two_smooth_pieces U UO W _ _
        (F i (HT (Finset.mem_insert_self _ _))) (smooth T TS) X]
      exact congrArg (fun y : ℝ=>gncActualOrdinaryWord W (f i) x+y) (ih TS X)
  exact bySet S Subset.rfl

set_option maxHeartbeats 13000000 in
/-- Pull back the actual coefficient error through the same
smooth fixed-ratio four-dimensional map. Every source word
still has its own linear O(ε) price. The multiplier is a real
fixed source-chart coefficient, which may be a metric
Jacobian slot; the proof does not assume separate stationarity
of the angles or the time coordinate. -/
theorem actualNH_all_true_native_words_keep_linear_error_through_the_same_fixed_ratio_physical_map_and_its_fixed_multiplier
    (P : SpaceTimeModel→SpaceTimeModel) (U V K L : Set SpaceTimeModel)
    (UO : IsOpen U) (VO : IsOpen V) (KC : IsCompact K) (KU : K⊆U)
    (PM : MapsTo P U V) (PK : MapsTo P K L)
    (PS : ContDiffOn ℝ ∞ P U)
    (a : SpaceTimeModel→ℝ) (AS : ContDiffOn ℝ ∞ a U)
    (u : ℝ→SpaceTimeModel→ℝ) (US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) V)
    (R : ActualNHLinearNativeWordError L u) :
    ActualNHLinearNativeWordError K (fun ε=>a*(u ε∘P)) := by
  classical
  have go (I : List Ix4) : ∀ (a : SpaceTimeModel→ℝ) (_AS : ContDiffOn ℝ ∞ a U)
      (u : ℝ→SpaceTimeModel→ℝ) (_US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) V),
      ActualNHLinearNativeWordError L u →
      ∃ B≥0,∀ ε∈Ioo (0:ℝ) 1,∀ x∈K,|gncActualOrdinaryWord I.reverse (a*(u ε∘P)) x|≤B*ε := by
    induction I with
    | nil =>
      intro a AS u US rate
      obtain ⟨A,AB⟩ := KC.exists_bound_of_continuousOn (AS.continuousOn.mono KU)
      obtain ⟨B,B₀,BP⟩ := rate []
      refine ⟨|A| * B,mul_nonneg (abs_nonneg _) B₀,?_⟩
      intro ε E x X
      have up : |a x|≤|A| := (show |a x|≤A from AB x X).trans (le_abs_self _)
      change |a x*u ε (P x)|≤_
      rw [abs_mul,mul_assoc]
      exact mul_le_mul up (BP ε E (P x) (PK X)) (abs_nonneg _) (abs_nonneg _)
    | cons i I ih =>
      intro a AS u US rate
      let b := gncActualOrdinaryWord [i] a
      let a' (j : Ix4) := a*actualNHNativeTransitionColumn P i j
      let u' (j : Ix4) (ε : ℝ) := gncActualOrdinaryWord [j] (u ε)
      have bS := actualNH_native_word_is_smooth_on_the_same_open_room U UO a AS [i]
      have aS (j : Ix4) : ContDiffOn ℝ ∞ (a' j) U :=
        AS.mul (actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room P U UO PS i j)
      have uS (j : Ix4) (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (u' j ε) V :=
        actualNH_native_word_is_smooth_on_the_same_open_room V VO (u ε) (US ε E) [j]
      have uR (j : Ix4) : ActualNHLinearNativeWordError L (u' j) := by
        intro W
        obtain ⟨B,B₀,Z⟩ := rate (W++[j])
        refine ⟨B,B₀,fun ε E x X=>?_⟩
        rw [←actualNH_native_word_compose_append W [j] (u ε)]
        exact Z ε E x X
      obtain ⟨A,A₀,AB⟩ := ih b bS u US rate
      have each (j : Ix4) := ih (a' j) (aS j) (u' j) (uS j) (uR j)
      choose B B₀ bounds using each
      let M := A+∑ j : Ix4,B j
      have M₀ : 0≤M := add_nonneg A₀ (Finset.sum_nonneg (fun j _=>B₀ j))
      refine ⟨M,M₀,?_⟩
      intro ε E x X
      let w (j : Ix4) := a' j*(u' j ε∘P)
      let g := b*(u ε∘P)
      let h : SpaceTimeModel→ℝ := fun x=>∑ j : Ix4,w j x
      have gS : ContDiffOn ℝ ∞ g U := bS.mul ((US ε E).comp PS PM)
      have wS (j : Ix4) : ContDiffOn ℝ ∞ (w j) U := (aS j).mul ((uS j ε E).comp PS PM)
      have hS : ContDiffOn ℝ ∞ h U := by
        have Q (s : Finset Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ j∈s,w j z) U := by
          induction s using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=U))
          | @insert j s J ih =>
            simp only [Finset.sum_insert J]
            exact (wS j).add ih
        exact Q Finset.univ
      have exactFirst : EqOn (gncActualOrdinaryWord [i] (a*(u ε∘P))) (g+h) U := by
        intro z Z
        exact actualNH_the_true_product_chain_rule_in_the_fixed_ratio_scaled_chart_keeps_its_own_time_and_space_terms
          P (u ε) a z ((PS.contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp))
          (((US ε E).contDiffAt (VO.mem_nhds (PM Z))).differentiableAt (by simp))
          ((AS.contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp)) i
      rw [List.reverse_cons,actualNH_native_word_compose_append]
      rw [actualNH_native_word_agrees_on_the_same_open_room U UO I.reverse _ _ exactFirst (KU X)]
      rw [actualNH_native_word_add_two_smooth_pieces U UO I.reverse g h gS hS (KU X)]
      change |gncActualOrdinaryWord I.reverse g x+
        gncActualOrdinaryWord I.reverse (fun z=>∑ j : Ix4,w j z) x|≤M*ε
      rw [actualNH_native_word_finite_sum_on_its_own_open_room U UO I.reverse Finset.univ w (fun j _=>wS j) (KU X)]
      calc
        _≤|gncActualOrdinaryWord I.reverse g x|+|∑ j : Ix4,gncActualOrdinaryWord I.reverse (w j) x| := abs_add_le _ _
        _≤A*ε+∑ j : Ix4,B j*ε := add_le_add (AB ε E x X)
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>bounds j ε E x X)))
        _=M*ε := by simp only [M,add_mul,Finset.sum_mul]
  intro I
  simpa only [List.reverse_reverse] using go I.reverse a AS u US R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_all_true_native_words_keep_linear_error_through_the_same_fixed_ratio_physical_map_and_its_fixed_multiplier
