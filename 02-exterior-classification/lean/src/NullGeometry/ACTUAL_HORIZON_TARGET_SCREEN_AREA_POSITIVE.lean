import TOD6_HORIZON_SCREEN_CLM_INJECTIVE
import TOD6_HORIZON_TRUE_EXP_IMMERSION_AT_CENTER_R2
import TOD6_HORIZON_SCREEN_POSITIVE_DEFINITE_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY
import TOD6_HORIZON_BOOST_IMMERSION_SECOND_ZERO_R2

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The same two actual target screen axes that enter the boost
limit give a positive determinant on a whole real exponential germ. -/
theorem actual_horizon_target_screen_area_positive
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hz : z ∈ (extChartAt STModel p).target)
    (T K U V : SpaceTimeModel) (h : HorizonScreenGram (chartB (coordTensor H.g p) z) T K U V) :
    let W := fun y => A.exp (z,horizonScreenParameterCLM K U V y)
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let gW := fun y a b => immersionMetric (coordTensor H.g p) W y (Q a) (Q b)
    ∀ᶠ y in 𝓝 (0 : SpaceModel), 0 < rayGramDet (gW y 1 1) (gW y 1 2) (gW y 2 2) := by
  dsimp only
  let P := horizonScreenParameterCLM K U V
  let W := fun y => A.exp (z,P y)
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := coordTensor H.g p
  obtain ⟨h0,hW,hD⟩ := horizon_true_exp_immersion_at_center A P
  change W 0 = z at h0
  have hZ : W 0 ∈ (extChartAt STModel p).target := h0.symm ▸ hz
  have hCont (a b : Fin 3) : ContinuousAt (fun y => immersionMetric G W y (Q a) (Q b)) 0 :=
    (immersionMetric_diff (j:=W) (x:=0) (actualMetricJetAt H.g H.g_smooth p _ hZ) hW (Q a) (Q b)).continuousAt
  have h1 : P (Q 1) = U := by
    dsimp [P,Q]
    rw [horizonScreenParameterCLM_read]
    simp
  have h2 : P (Q 2) = V := by
    dsimp [P,Q]
    rw [horizonScreenParameterCLM_read]
    simp
  apply horizon_screen_gram_positive_near_center (hCont 1 1) (hCont 1 2) (hCont 2 2)
  · change chartB G (W 0) (fderiv ℝ W 0 (Q 1)) (fderiv ℝ W 0 (Q 1)) = 1
    rw [h0,hD.fderiv,h1]
    exact h.2.2.2.1
  · change chartB G (W 0) (fderiv ℝ W 0 (Q 1)) (fderiv ℝ W 0 (Q 2)) = 0
    rw [h0,hD.fderiv,h1,h2]
    exact h.2.2.2.2.2.1
  · change chartB G (W 0) (fderiv ℝ W 0 (Q 2)) (fderiv ℝ W 0 (Q 2)) = 1
    rw [h0,hD.fderiv,h2]
    exact h.2.2.2.2.1

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_target_screen_area_positive
