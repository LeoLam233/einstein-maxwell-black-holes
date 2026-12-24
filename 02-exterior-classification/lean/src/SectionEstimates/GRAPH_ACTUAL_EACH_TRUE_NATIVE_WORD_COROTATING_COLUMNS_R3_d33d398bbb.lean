import TOD4_TOD5_GRAPH_ACTUAL_FIXED_SMOOTH_FACTORS_PRESERVE_EVERY_TRUE_SCALED_GAUSSIAN_WORD_AT_LINEAR_ORDER_R3
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2

namespace EMClassification.Tod4
open Set Function Filter Topology WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHNativeTransitionColumn (P : SpaceTimeModel→SpaceTimeModel) (i j : Ix4) :
    SpaceTimeModel→ℝ := fun x=>axisRead j (fderiv ℝ P x (eAxis i))

theorem actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room
    (P : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel) (UO : IsOpen U)
    (F : ContDiffOn ℝ ∞ P U) (i j : Ix4) :
    ContDiffOn ℝ ∞ (actualNHNativeTransitionColumn P i j) U := by
  have d := (F.fderiv_of_isOpen UO (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=eAxis i))
  exact (axisRead j).contDiff.contDiffOn.comp d (fun _ _=>mem_univ _)

/-- This is the actual chain rule through the physical scaled
coordinate map. All four column reads are kept. In particular
changing to a rotating angle does not delete the time column. -/
theorem actualNH_the_true_single_native_word_through_the_scaled_physical_map_reads_all_four_written_columns
    (P : SpaceTimeModel→SpaceTimeModel) (u : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (pD : DifferentiableAt ℝ P x)
    (uD : DifferentiableAt ℝ u (P x)) (i : Ix4) :
    gncActualOrdinaryWord [i] (u∘P) x=
      ∑ j : Ix4,actualNHNativeTransitionColumn P i j x*gncActualOrdinaryWord [j] u (P x) := by
  let v := fderiv ℝ P x (eAxis i)
  let D := fderiv ℝ u (P x)
  have H : fderiv ℝ (u∘P) x=D.comp (fderiv ℝ P x) :=
    (uD.hasFDerivAt.comp x pD.hasFDerivAt).fderiv
  change fderiv ℝ (u∘P) x (eAxis i)=∑ j : Ix4,v j*D (eAxis j)
  rw [H]
  change D v=_
  have Z := congrArg D (sum_smul_eAxis v).symm
  rw [map_sum] at Z
  simpa only [map_smul,smul_eq_mul] using Z

theorem actualNH_one_true_native_word_of_a_weighted_scalar_product_reads_both_physical_derivatives
    (f g : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) (i : Ix4) :
    gncActualOrdinaryWord [i] (f*g) x=
      gncActualOrdinaryWord [i] f x*g x+f x*gncActualOrdinaryWord [i] g x := by
  change fderiv ℝ (f*g) x (eAxis i)=_
  rw [(F.hasFDerivAt.mul G.hasFDerivAt).fderiv]
  change _=fderiv ℝ f x (eAxis i)*g x+f x*fderiv ℝ g x (eAxis i)
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 7000000 in
/-- The real source-chart product of one fixed smooth
multiplier and one scalar written in target coordinates
differentiates to one original term and four actual target
terms. This is the recurrence used for all higher scaled
words and, later, the physical tensor pullback. -/
theorem actualNH_the_true_product_chain_rule_in_the_fixed_ratio_scaled_chart_keeps_its_own_time_and_space_terms
    (P : SpaceTimeModel→SpaceTimeModel) (u a : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (pd : DifferentiableAt ℝ P x)
    (ud : DifferentiableAt ℝ u (P x)) (ad : DifferentiableAt ℝ a x) (i : Ix4) :
    gncActualOrdinaryWord [i] (a*(u∘P)) x =
      gncActualOrdinaryWord [i] a x*u (P x) +
      ∑ j : Ix4,(a x*actualNHNativeTransitionColumn P i j x)*gncActualOrdinaryWord [j] u (P x) := by
  rw [actualNH_one_true_native_word_of_a_weighted_scalar_product_reads_both_physical_derivatives
    a (u∘P) x ad (ud.comp x pd) i]
  rw [actualNH_the_true_single_native_word_through_the_scaled_physical_map_reads_all_four_written_columns
    P u x pd ud i,Finset.mul_sum]
  change gncActualOrdinaryWord [i] a x*u (P x)+_=_
  apply congrArg (fun z : ℝ=>gncActualOrdinaryWord [i] a x*u (P x)+z)
  exact Finset.sum_congr rfl (fun _ _=>by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room
#print axioms EMClassification.Tod4.actualNH_the_true_single_native_word_through_the_scaled_physical_map_reads_all_four_written_columns
#print axioms EMClassification.Tod4.actualNH_one_true_native_word_of_a_weighted_scalar_product_reads_both_physical_derivatives
#print axioms EMClassification.Tod4.actualNH_the_true_product_chain_rule_in_the_fixed_ratio_scaled_chart_keeps_its_own_time_and_space_terms
