import TOD6_HORIZON_PHYSICAL_GRAPH_RESTRICT_INTEGRABLE_R2

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_physical_graph_gap_weak_on_compact
    (G : Cov2) (b w : SpaceModel → ℝ) {K : Set SpaceModel} (hK : IsCompact K)
    (ψ : SpaceModel → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψK : tsupport ψ ⊆ K)
    {T : ℝ} (hBox : ∀ x ∈ K, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hJets : ∀ x ∈ K, ∀ t ∈ Icc (-T) T,
      (∀ i j, ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) t) ∧
      ∀ i, ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) t)
    (hAb : ∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (b x) j) K)
    (hCb : ∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (b x)) K)
    (hAw : ∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (w x) j) K)
    (hCw : ∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (w x)) K)
    {B : ℝ} (hB : 0 ≤ B) :
    let μ := (volume : Measure SpaceModel).restrict K
    let A := horizonPhysicalGraphA G
    let C := horizonPhysicalGraphC G
    let D := fun (f : SpaceModel → ℝ) x i => fderiv ℝ f x (nullAreaWrittenAxis i)
    let F := fun (f : SpaceModel → ℝ) x =>
      ∑ i : Fin 3, ((∑ j : Fin 3, A x i (f x) j*D f x j)+C x i (f x))*D ψ x i
    let drift := fun x i => ∫ θ in (0:ℝ)..1,
      (∑ j, deriv (fun u => A x i u j) (b x+θ*(w x-b x))*D w x j)+
      deriv (C x i) (b x+θ*(w x-b x))
    (∀ᵐ x ∂μ, DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ w x) →
    (∀ i, ∀ᵐ x ∂μ, |D b x i| ≤ B) → (∀ i, ∀ᵐ x ∂μ, |D w x i| ≤ B) →
    (∫ x, F b x) ≤ 0 → (∫ x, F w x) = 0 →
    0 ≤ ∫ x, ∑ i : Fin 3,
      ((∑ j : Fin 3, A x i (b x) j*D (w-b) x j)+drift x i*(w x-b x))*D ψ x i ∂μ := by
  dsimp only
  intro hDiff hDb hDw hSub hSol
  let μ := (volume : Measure SpaceModel).restrict K
  let A := horizonPhysicalGraphA G
  let C := horizonPhysicalGraphC G
  let D := fun (f : SpaceModel → ℝ) x i => fderiv ℝ f x (nullAreaWrittenAxis i)
  let q := fun (f : SpaceModel → ℝ) x i => (∑ j : Fin 3, A x i (f x) j*D f x j)+C x i (f x)
  have hR (f : SpaceModel → ℝ) := horizon_restrict_same_base_flux volume (q f) nullAreaWrittenAxis ψ hK.measurableSet hψK
  have hT₁ : ∀ᵐ x ∂μ, ∀ θ ∈ uIcc (0:ℝ) 1, b x+θ*(w x-b x) ∈ Icc (-T) T := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    obtain ⟨h₁,h₂⟩ := hBox x hx
    refine ⟨?_,?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr hθ.2),
        mul_nonneg (sub_nonneg.mpr h₂.1) hθ.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr hθ.2),
        mul_nonneg (sub_nonneg.mpr h₂.2) hθ.1]
  have hA₁ : ∀ᵐ x ∂μ, ∀ i j t, t ∈ Icc (-T) T →
      ContDiffAt ℝ 1 (fun u => A x i u j) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx i j t ht
    exact (hJets x hx t ht).1 i j
  have hC₁ : ∀ᵐ x ∂μ, ∀ i t, t ∈ Icc (-T) T → ContDiffAt ℝ 1 (C x i) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx i t ht
    exact (hJets x hx t ht).2 i
  apply horizon_physical_graph_comparison_weak μ G b w ψ (fun _ => Icc (-T) T) hT₁ hA₁ hC₁ hDiff
    (horizon_physical_graph_flux_restrict_integrable G hK b ψ hψ hAb hCb hB hDb)
    (horizon_physical_graph_flux_restrict_integrable G hK w ψ hψ hAw hCw hB hDw)
  · exact (hR b).symm.trans_le hSub
  · exact (hR w).symm.trans hSol

end
end EMClassification
#print axioms EMClassification.horizon_physical_graph_gap_weak_on_compact