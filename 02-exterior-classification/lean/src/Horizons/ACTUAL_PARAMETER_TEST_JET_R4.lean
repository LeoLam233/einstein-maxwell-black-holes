import TOD6_HORIZON_SUPPORT_RECTANGULAR_JET_R2
import NULL_AREA_GRADIENT_CONTDIFF_R2

open Set Function Metric
open scoped ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_chartB_composed_continuousAt
    {E : Type*} [TopologicalSpace E] {x : E} (G : Cov2)
    (P U V : E → SpaceTimeModel)
    (hG : ∀ i j, ContinuousAt (fun q => G q i j) (P x))
    (hP : ContinuousAt P x) (hU : ContinuousAt U x) (hV : ContinuousAt V x) :
    ContinuousAt (fun y => chartB G (P y) (U y) (V y)) x := by
  have hSum (s : Finset Ix4) (f : Ix4 → E → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
      ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (show ContinuousAt (fun _ : E => (0:ℝ)) x from continuousAt_const)
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  simp_rw [chartB_eval]
  apply hSum
  intro i _
  apply hSum
  intro j _
  exact ((hG i j).comp hP).mul (((EuclideanSpace.proj i).continuous.continuousAt.comp hU).mul
    ((EuclideanSpace.proj j).continuous.continuousAt.comp hV))

theorem horizon_actual_parameter_test_jet_continuousAt
    (G : Cov2) (P : SpaceModel → SpaceTimeModel) (φ : SpaceTimeModel → ℝ)
    (v : SpaceModel) {x : SpaceModel} (hP : ContDiffAt ℝ (1+1) P x)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) (P x))
    (hN : (G (P x)).det ≠ 0) (hφ : ContDiffAt ℝ (1+1) φ (P x)) :
    ContinuousAt (fun y => chartB G (P y) (fderiv ℝ P y v) (chartGradient G φ (P y))) x :=
  horizon_chartB_composed_continuousAt G P _ _ (fun i j => (hG i j).continuousAt)
    hP.continuousAt
    (hP.fderiv_right_succ.clm_apply contDiffAt_const).continuousAt
    ((nullArea_chartGradient_contDiffAt G hG hN hφ).continuousAt.comp hP.continuousAt)

end
end EMClassification
#print axioms EMClassification.horizon_chartB_composed_continuousAt
#print axioms EMClassification.horizon_actual_parameter_test_jet_continuousAt