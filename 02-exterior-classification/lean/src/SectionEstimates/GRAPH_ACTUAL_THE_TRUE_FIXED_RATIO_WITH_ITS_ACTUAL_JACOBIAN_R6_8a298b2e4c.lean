import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_FIXED_RATIO_PHYSICAL_MAP_PRESERVES_ALL_TRUE_LINEAR_SCALED_WORD_ERRORS_R6
import integration_tod3.StationaryActualCoordinateConnection

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 12600000 in
/-- Two actual metrics are pulled back through the very same
four-dimensional fixed-ratio chart map. Its two true Jacobian
columns are treated as smooth native multipliers. Every
resulting scaled metric word inherits the underlying linear
error, including terms in which derivatives strike the
corotating transformation or the true time column. -/
theorem actualNH_the_fixed_ratio_actual_tensor_pullback_carries_every_original_linear_metric_word_error
    (P : SpaceTimeModel→SpaceTimeModel) (U V K L : Set SpaceTimeModel)
    (UO : IsOpen U) (VO : IsOpen V) (KC : IsCompact K) (KU : K⊆U)
    (PM : MapsTo P U V) (PK : MapsTo P K L)
    (PS : ContDiffOn ℝ ∞ P U)
    (g : ℝ→Cov2) (h : Cov2)
    (gS : ∀ i j ε,ε∈Ioo (0:ℝ) 1→ContDiffOn ℝ ∞ (fun z=>g ε z i j) V)
    (hS : ∀ i j,ContDiffOn ℝ ∞ (fun z=>h z i j) V)
    (R : ∀ i j,ActualNHLinearNativeWordError L (fun ε z=>g ε z i j-h z i j)) :
    ∀ i j,ActualNHLinearNativeWordError K
      (fun ε z=>actualCoordinatePull P (g ε) z i j-actualCoordinatePull P h z i j) := by
  classical
  intro i j I
  let A (b a : Ix4) : SpaceTimeModel→ℝ :=
    actualNHNativeTransitionColumn P i a*actualNHNativeTransitionColumn P j b
  let D (b a : Ix4) (ε : ℝ) := fun z=>g ε z a b-h z a b
  let w (b a : Ix4) (ε : ℝ) := A b a*(D b a ε∘P)
  have AS (b a : Ix4) : ContDiffOn ℝ ∞ (A b a) U :=
    (actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room P U UO PS i a).mul
      (actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room P U UO PS j b)
  have DS (b a : Ix4) (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (D b a ε) V :=
    (gS a b ε E).sub (hS a b)
  have WS (b a : Ix4) (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (w b a ε) U :=
    (AS b a).mul ((DS b a ε E).comp PS PM)
  have each (b a : Ix4) := (actualNH_all_true_native_words_keep_linear_error_through_the_same_fixed_ratio_physical_map_and_its_fixed_multiplier
    P U V K L UO VO KC KU PM PK PS (A b a) (AS b a) (D b a) (DS b a) (R a b)) I
  choose C C₀ price using each
  let B := ∑ b : Ix4,∑ a : Ix4,C b a
  have B₀ : 0≤B := Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun a _=>C₀ b a))
  refine ⟨B,B₀,?_⟩
  intro ε E x X
  let e := fun z=>actualCoordinatePull P (g ε) z i j-actualCoordinatePull P h z i j
  let d := fun z=>∑ b : Ix4,∑ a : Ix4,w b a ε z
  have same : EqOn e d U := by
    intro z Z
    have pD := ((PS.contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp))
    let J := actualChartJacobian P z
    have slot (a b : Ix4) : J a b=actualNHNativeTransitionColumn P b a z :=
      actual_axis_jacobian P z pD a b
    change (J.transpose*g ε (P z)*J) i j-(J.transpose*h (P z)*J) i j=_
    rw [←Matrix.sub_apply,←Matrix.sub_mul,←Matrix.mul_sub]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [slot a i,slot b j]
    change _=actualNHNativeTransitionColumn P i a z*actualNHNativeTransitionColumn P j b z*
      (g ε (P z) a b-h (P z) a b)
    ring
  have row (b : Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ a : Ix4,w b a ε z) U := by
    have sum (Q : Finset Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ a∈Q,w b a ε z) U := by
      induction Q using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=U))
      | @insert a Q AQ ih =>
        simp only [Finset.sum_insert AQ]
        exact (WS b a ε E).add ih
    exact sum Finset.univ
  change |gncActualOrdinaryWord I e x|≤_
  rw [actualNH_native_word_agrees_on_the_same_open_room U UO I e d same (KU X)]
  change |gncActualOrdinaryWord I (fun z=>∑ b : Ix4,∑ a : Ix4,w b a ε z) x|≤_
  rw [actualNH_native_word_finite_sum_on_its_own_open_room U UO I Finset.univ _ (fun b _=>row b) (KU X)]
  have rowWord (b : Ix4) : gncActualOrdinaryWord I (fun z=>∑ a : Ix4,w b a ε z) x=
      ∑ a : Ix4,gncActualOrdinaryWord I (w b a ε) x :=
    actualNH_native_word_finite_sum_on_its_own_open_room U UO I Finset.univ (fun a=>w b a ε)
      (fun a _=>WS b a ε E) (KU X)
  simp only [rowWord]
  calc
    _≤∑ b : Ix4,|∑ a : Ix4,gncActualOrdinaryWord I (w b a ε) x| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ b : Ix4,∑ a : Ix4,C b a*ε := Finset.sum_le_sum (fun b _=>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _=>price b a ε E x X)))
    _=B*ε := by simp only [B,Finset.sum_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_the_fixed_ratio_actual_tensor_pullback_carries_every_original_linear_metric_word_error
