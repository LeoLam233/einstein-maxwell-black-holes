import TOD4_DEGENERATE_END_ACTUAL_NH_SMOOTH_STATIONARY_FIELDS
import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_SCREEN_MAXWELL_CONSERVATION_R2

/-! Raising the same true field in the same four-dimensional
limiting metric gives the required smooth skew family of
Maxwell currents. No independently prescribed field enters. -/
namespace EMClassification.Tod4.ActualSmoothNHWrittenData
open Set Filter Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
variable {U : Set SpaceTimeModel} (P : ActualSmoothNHWrittenData U)

private theorem nh_actual_finite_smooth_sum (U : Set SpaceTimeModel) (S : Finset Ix4)
    (f : Ix4→SpaceTimeModel→ℝ) (t : ∀ i∈S,ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x=>∑ i∈S,f i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
  | insert i s H R =>
    simp only [Finset.sum_insert H]
    exact (t i (Finset.mem_insert_self _ _)).add (R (fun j J=>t j (Finset.mem_insert_of_mem J)))

theorem field_raised_smooth (o : IsOpen U) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>raiseTwo P.metric P.field y i j) U := by
  have inv := actualMatrix_inverse_coefficient_contDiffOn U P.metric P.metric_smooth
    (fun x X=>(P.metric_lorentz_det x X).ne)
  simp_rw [←actualNH_raw_raise_is_same_Maxwell_tensor]
  unfold actualNHTailRaisedMaxwell
  apply nh_actual_finite_smooth_sum
  intro a _
  apply nh_actual_finite_smooth_sum
  intro b _
  exact ((inv i a).mul (inv j b)).mul (P.field_smooth o a b)

theorem field_raised_skew (x : SpaceTimeModel) (i j : Ix4) :
    raiseTwo P.metric P.field x i j= -raiseTwo P.metric P.field x j i := by
  rw [←actualNH_raw_raise_is_same_Maxwell_tensor,←actualNH_raw_raise_is_same_Maxwell_tensor]
  unfold actualNHTailRaisedMaxwell
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [P.field_skew x b a]
  ring

end
end EMClassification.Tod4.ActualSmoothNHWrittenData

#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.field_raised_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.field_raised_skew
