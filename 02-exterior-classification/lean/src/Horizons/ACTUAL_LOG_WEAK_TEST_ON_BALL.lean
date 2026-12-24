import TOD6_HORIZON_LOG_VECTOR_TEST_RESTRICT
import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_actual_log_weak_test_on_ball
    (A : SpaceModel → Fin 3 → Fin 3 → ℝ) (b c : SpaceModel → Fin 3 → ℝ)
    (d : SpaceModel → ℝ) (v : SpaceModel → ℝ)
    {Cv : NNReal} (hv : LipschitzWith Cv v) (hV : ∀ x, 0 ≤ v x)
    (τ : NNReal) (hτ : 0 < τ) (m : ℝ) (hm : 0 < m)
    {r : ℝ} :
    let K := closedBall (0:SpaceModel) r
    let D := fun (u : SpaceModel → ℝ) x i => fderiv ℝ u x (horizonWrittenBasis i)
    let z := fun x => Real.log ((m+(τ:ℝ))/(v x+τ))
    let AD := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)
    let J := fun x => horizonWrittenJ (b x) (v x) τ
    let B := fun x => (∑ i, ((AD x+J x) i+c x i)*D z x i)-d x*v x/(v x+τ)
    (∀ (f : SpaceModel → ℝ) (L : NNReal), LipschitzWith L f → (∀ x, 0 ≤ f x) →
      tsupport f ⊆ K → 0 ≤ ∫ x, (∑ i, ((∑ j, A x i j*D v x j)+b x i*v x)*D f x i)+
        ((∑ i, c x i*D v x i)+d x*v x)*f x) →
    ∀ (ψ : SpaceModel → ℝ) (L : NNReal), LipschitzWith L ψ → (∀ x, 0 ≤ ψ x) →
      tsupport ψ ⊆ K → 0 ≤ ∫ x in K,
        -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ ψ x))-ψ x*B x := by
  dsimp only
  intro hWeak ψ L hψ hPos hS
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0:SpaceModel) r).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  let Bψ : NNReal := ⟨max N 0,le_max_right _ _⟩
  have hBψ (x : SpaceModel) : |ψ x| ≤ Bψ := by
    by_cases hx : x ∈ closedBall (0:SpaceModel) r
    · exact (by simpa only [Real.norm_eq_abs] using hN x hx : |ψ x| ≤ N).trans (le_max_left _ _)
    · have he : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))
      simpa only [he,abs_zero] using (show (0:ℝ) ≤ Bψ from Bψ.coe_nonneg)
  have h := horizon_moser_actual_log_divergence_vector_test A b c d _ v ψ hv hψ hV hPos hBψ hS
    τ hτ m hm hWeak
  exact h.trans_eq (horizon_log_vector_test_restrict volume _ _ ψ measurableSet_closedBall hS)

end
end EMClassification
#print axioms EMClassification.horizon_actual_log_weak_test_on_ball
