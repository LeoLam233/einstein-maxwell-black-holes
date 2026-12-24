import TOD4_GRAPH_APPENDIX_QUANTITATIVE_LOG_WEAK_R4
import TOD6_HORIZON_ACTUAL_WEAK_STRONG_MINIMUM_R2

/-! Uniform positive phase on the same actual weak coordinates. The
phase factor is selected before the coefficients, functions and levels. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators RealInnerProductSpace
noncomputable section

theorem actualGraph_uniform_weak_positive_phase
    {h σ c₀ M J₀ J₁ D₀ : ℝ}
    (hh : 0<h) (hh₁ : h≤1) (hσ : 0<σ) (hc : 0<c₀)
    (hM : 0≤M) (hJ : 0≤J₀) (hJ₁ : 0≤J₁) (hD : 0≤D₀) :
    ∃ η>0,η≤1 ∧
    ∀ (A : SpaceModel→Fin 3→Fin 3→ℝ) (b c : SpaceModel→Fin 3→ℝ)
      (d v : SpaceModel→ℝ) (Cv : NNReal) (V : ℝ),
    LipschitzWith Cv v → (∀ x,v x∈Icc 0 V) →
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
    ∀ m>0, ∀ (P : Set SpaceModel),
      let μ₀ := (volume : Measure SpaceModel).restrict (horizonCenteredPhysicalCube h)
      σ*(μ₀ univ).toReal≤(μ₀ P).toReal →
      (∀ᵐ x ∂(μ₀.restrict P),m≤v x) →
      ∀ x∈ball (0:SpaceModel) (h/4),η*m≤v x := by
  obtain ⟨η,hη,hη₁,hP⟩ := actualGraph_quantitative_phase_from_log_weak hh hh₁ hσ
    (show 0 < c₀/2 by positivity) (show 0 ≤ 9*M by positivity) (show 0 ≤ 3*J₀ by positivity)
    (show 0 ≤ 3*(J₀+J₁)^2/(2*c₀)+D₀ by positivity)
  refine ⟨η,hη,hη₁,?_⟩
  intro A b c d v Cv V hv hV
  dsimp only
  intro hMA hMb hMc hMd hAb hBb hCb hDb hEll hWeak
  let z := fun m τ x => Real.log ((m+τ)/(v x+τ))
  let AD := fun m τ x => horizonWrittenAD (A x) (fderiv ℝ (z m τ) x)
  let J := fun (_m : ℝ) τ x => horizonWrittenJ (b x) (v x) τ
  let B := fun m τ x => (∑ i, ((AD m τ x+J m τ x) i+c x i)*
    fderiv ℝ (z m τ) x (horizonWrittenBasis i))-d x*v x/(v x+τ)
  have hhV (x : SpaceModel) := (hV x).1
  refine hP v Cv V hv hV AD J B ?_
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
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_uniform_weak_positive_phase
