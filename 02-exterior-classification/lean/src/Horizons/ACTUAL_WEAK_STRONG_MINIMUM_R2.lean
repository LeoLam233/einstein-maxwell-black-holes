import TOD6_HORIZON_ACTUAL_ZERO_FROM_LOG_WEAK_FAMILY_R2
import TOD6_HORIZON_LOG_VECTOR_DATA_MEASURABLE_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- Actual local strong minimum principle for a bounded Lipschitz
weak supersolution in dimension three. Lower-order divergence and
source terms are kept in the original coordinates. -/
theorem horizon_actual_nonnegative_weak_zero_on_smaller_ball
    (A : SpaceModel → Fin 3 → Fin 3 → ℝ) (b c : SpaceModel → Fin 3 → ℝ)
    (d v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v)
    {V h c₀ M J₀ J₁ D₀ : ℝ} (hV : ∀ x, v x ∈ Icc 0 V) (h₀ : v 0 = 0)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hc : 0 < c₀) (hM : 0 ≤ M)
    (hJ : 0 ≤ J₀) (hJ₁ : 0 ≤ J₁) (hD : 0 ≤ D₀) :
    let K := closedBall (0:SpaceModel) (2*h)
    let μ := (volume : Measure SpaceModel).restrict K
    let D := fun (u : SpaceModel → ℝ) x i => fderiv ℝ u x (horizonWrittenBasis i)
    (∀ i j, AEStronglyMeasurable (fun x => A x i j) μ) →
    (∀ i, AEStronglyMeasurable (fun x => b x i) μ) →
    (∀ i, AEStronglyMeasurable (fun x => c x i) μ) →
    AEStronglyMeasurable d μ →
    (∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ M) →
    (∀ᵐ x ∂μ, ∀ i, |b x i| ≤ J₀) →
    (∀ᵐ x ∂μ, ∀ i, |c x i| ≤ J₁) →
    (∀ᵐ x ∂μ, |d x| ≤ D₀) →
    (∀ᵐ x ∂μ, ∀ a : SpaceModel, c₀*‖a‖^2 ≤
      ∑ i : Fin 3, (∑ j : Fin 3, A x i j*a j)*a i) →
    (∀ (f : SpaceModel → ℝ) (L : NNReal), LipschitzWith L f → (∀ x, 0 ≤ f x) →
      tsupport f ⊆ K → 0 ≤ ∫ x, (∑ i, ((∑ j, A x i j*D v x j)+b x i*v x)*D f x i)+
        ((∑ i, c x i*D v x i)+d x*v x)*f x) →
    EqOn v 0 (ball (0:SpaceModel) (h/4)) := by
  dsimp only
  intro hMA hMb hMc hMd hAb hBb hCb hDb hEll hWeak
  let z := fun m τ x => Real.log ((m+τ)/(v x+τ))
  let AD := fun m τ x => horizonWrittenAD (A x) (fderiv ℝ (z m τ) x)
  let J := fun (_m : ℝ) τ x => horizonWrittenJ (b x) (v x) τ
  let B := fun m τ x => (∑ i, ((AD m τ x+J m τ x) i+c x i)*
    fderiv ℝ (z m τ) x (horizonWrittenBasis i))-d x*v x/(v x+τ)
  have hhV (x : SpaceModel) := (hV x).1
  apply horizon_actual_zero_from_log_weak_family v hv hV h₀ hh hh₁
    (show 0 < c₀/2 by positivity) (show 0 ≤ 9*M by positivity) (show 0 ≤ 3*J₀ by positivity)
    (show 0 ≤ 3*(J₀+J₁)^2/(2*c₀)+D₀ by positivity) AD J B
  intro m hm τ hτ t ht htB
  dsimp only
  let μ := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) t)
  let K := closedBall (0:SpaceModel) (2*h)
  have hSub : closedBall (0:SpaceModel) t ⊆ K := closedBall_subset_closedBall htB
  have hμLe : μ ≤ (volume : Measure SpaceModel).restrict K := Measure.restrict_mono hSub le_rfl
  have hμAC := Measure.absolutelyContinuous_of_le hμLe
  have hAE {P : SpaceModel → Prop} (hP : ∀ᵐ x ∂((volume : Measure SpaceModel).restrict K), P x) :
      ∀ᵐ x ∂μ, P x := ae_iff.mpr (hμAC (ae_iff.mp hP))
  obtain ⟨Cz,CW,MW,hz,_,_⟩ := horizon_log_shift_and_weight_are_admissible v hv hV hm hτ
  obtain ⟨hAd,hJm,hBm⟩ := horizon_log_vector_data_aemeasurable μ A b c d v (z m τ)
    hv.continuous τ (fun i j => (hMA i j).mono_ac hμAC) (fun i => (hMb i).mono_ac hμAC)
    (fun i => (hMc i).mono_ac hμAC) (hMd.mono_ac hμAC)
  obtain ⟨hCo,hAcc,hBound⟩ := horizon_log_vector_data_aebounded μ A b c d v hhV hm hτ hc
    hM hJ hJ₁ hD (ae_restrict_of_ae (hv.ae_differentiableAt (μ:=(volume : Measure SpaceModel))))
    (hAE hAb) (hAE hBb) (hAE hCb) (hAE hDb) (hAE hEll)
  refine ⟨hAd,hJm,hBm,hBound hz,hCo,hAcc,?_⟩
  let τ' : NNReal := ⟨τ,hτ.le⟩
  exact horizon_actual_log_weak_test_on_ball A b c d v hv hhV τ' (show 0 < τ' from hτ) m hm
    (fun f L hL hf hS => hWeak f L hL hf (hS.trans hSub))

end
end EMClassification
#print axioms EMClassification.horizon_actual_nonnegative_weak_zero_on_smaller_ball
