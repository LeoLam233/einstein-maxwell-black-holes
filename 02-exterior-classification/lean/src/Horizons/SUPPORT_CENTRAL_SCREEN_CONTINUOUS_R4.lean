import TOD6_HORIZON_ACTUAL_PARAMETER_TEST_JET_R4
import TOD6_ACTUAL_SUPPORT_AFFINE_METRIC_JET_R2
import TOD6_HORIZON_UPPER_GRAPH_PARAMETER_RECTANGLE_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_support_gram_and_conormal_continuousAt
    (G : Cov2) (P : SpaceModel → SpaceTimeModel) (u v : SpaceModel)
    {x : SpaceModel} (hP : ContDiffAt ℝ (1+1) P x)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) (P x)) :
    ContinuousAt (fun y => immersionMetric G P y u v) x ∧
    ContinuousAt (fun y => chartB G (P y) (eAxis 0) (fderiv ℝ P y v)) x := by
  have hM : ∀ i j, ContinuousAt (fun q => G q i j) (P x) := fun i j => (hG i j).continuousAt
  have hd (w : SpaceModel) : ContinuousAt (fun y => fderiv ℝ P y w) x :=
    (hP.fderiv_right_succ.clm_apply contDiffAt_const).continuousAt
  exact ⟨horizon_chartB_composed_continuousAt G P _ _ hM hP.continuousAt (hd u) (hd v),
    horizon_chartB_composed_continuousAt G P _ _ hM hP.continuousAt continuousAt_const (hd v)⟩

theorem horizon_support_central_screen_continuous
    (G : Cov2) (P : SpaceModel → SpaceTimeModel)
    (u v k : SpaceModel) {r : ℝ} :
    let p := fun y : LabelPlane => rayParameterFrame (0,y)
    let κ := fun x => chartB G (P x) (eAxis 0) (fderiv ℝ P x k)
    let Δ := fun x => rayGramDet (immersionMetric G P x u u)
      (immersionMetric G P x u v) (immersionMetric G P x v v)
    (∀ y ∈ closedBall (0 : LabelPlane) r,
      ContDiffAt ℝ (1+1) P (p y) ∧
        ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) (P (p y))) →
    ContinuousOn (κ ∘ p) (closedBall (0 : LabelPlane) r) ∧
      ContinuousOn (Δ ∘ p) (closedBall (0 : LabelPlane) r) := by
  dsimp only
  intro h
  have he : Continuous (fun y : LabelPlane => rayParameterFrame (0,y)) :=
    rayParameterFrame.continuous.comp (continuous_const.prodMk continuous_id)
  constructor
  · intro y hy
    exact (((horizon_support_gram_and_conormal_continuousAt G P u k (h y hy).1 (h y hy).2).2).comp_of_eq
      he.continuousAt rfl).continuousWithinAt
  · intro y hy
    have hf (a b : SpaceModel) :=
      ((horizon_support_gram_and_conormal_continuousAt G P a b (h y hy).1 (h y hy).2).1).comp_of_eq
        (he.continuousAt (x:=y)) rfl
    exact (show ContinuousAt (fun w : LabelPlane => rayGramDet
      (immersionMetric G P (rayParameterFrame (0,w)) u u)
      (immersionMetric G P (rayParameterFrame (0,w)) u v)
      (immersionMetric G P (rayParameterFrame (0,w)) v v)) y from by
        unfold rayGramDet
        exact ((hf u u).mul (hf v v)).sub ((hf u v).mul (hf u v))).continuousWithinAt

end
end EMClassification
#print axioms EMClassification.horizon_support_gram_and_conormal_continuousAt
#print axioms EMClassification.horizon_support_central_screen_continuous