import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section

variable {E F V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace V] [TopologicalSpace Y] [ChartedSpace V Y]
variable {I : ModelWithCorners ℝ F V}

private theorem c30rTod5_the_written_physical_angular_reader_and_its_native_manifold_inverse_have_inverse_differentials_even_in_distinct_written_models
    (e : OpenPartialHomeomorph Y E) (q : Y) (Q : q∈e.source)
    (F : ContMDiffOn I (𝓘(ℝ,E)) ∞ e e.source)
    (B : ContMDiffOn (𝓘(ℝ,E)) I ∞ e.symm e.target) (v : TangentSpace I q) :
    mfderiv (𝓘(ℝ,E)) I e.symm (e q) (mfderiv I (𝓘(ℝ,E)) e q v)=v := by
  have forward : MDifferentiableAt I (𝓘(ℝ,E)) e q :=
    (F.contMDiffAt (e.open_source.mem_nhds Q)).mdifferentiableAt (by simp)
  have back : MDifferentiableAt (𝓘(ℝ,E)) I e.symm (e q) :=
    (B.contMDiffAt (e.open_target.mem_nhds (e.map_source Q))).mdifferentiableAt (by simp)
  have eq : (e.symm∘e : Y→Y)=ᶠ[𝓝 q] id :=
    (e.open_source.eventually_mem Q).mono (fun y Y=>e.left_inv Y)
  have idD : (mfderiv I I (e.symm∘e : Y→Y) q) v=v := by
    have h := eq.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  exact (mfderiv_comp_apply q back forward v).symm.trans idD

/-- In the actual angular room of a terminal cap, the sphere metric and
both angular vector fields are read from the same original physical point.
Their change of coordinates is the derivative of the actual angular chart
transition. No second metric, angular phase or deformation data is assumed. -/
theorem c30rTod5_the_same_heterogeneous_angular_transition_moves_the_original_gamma_screen_and_both_physical_drifts_to_the_common_filling_model
    (e₀ e₁ : OpenPartialHomeomorph Y E) (q : Y) (S₀ : q∈e₀.source) (S₁ : q∈e₁.source)
    (F₀ : ContMDiffOn I (𝓘(ℝ,E)) ∞ e₀ e₀.source)
    (I₀ : ContMDiffOn (𝓘(ℝ,E)) I ∞ e₀.symm e₀.target)
    (F₁ : ContMDiffOn I (𝓘(ℝ,E)) ∞ e₁ e₁.source)
    (I₁ : ContMDiffOn (𝓘(ℝ,E)) I ∞ e₁.symm e₁.target)
    (Γ : Y→ℝ) (γ : TangentSpace I q→L[ℝ]TangentSpace I q→L[ℝ]ℝ)
    (A W : TangentSpace I q) :
    let P := fderiv ℝ (e₁∘e₀.symm : E→E) (e₀ q)
    let D₀ := mfderiv (𝓘(ℝ,E)) I e₀.symm (e₀ q)
    let D₁ := mfderiv (𝓘(ℝ,E)) I e₁.symm (e₁ q)
    let U₀ := mfderiv I (𝓘(ℝ,E)) e₀ q
    let U₁ := mfderiv I (𝓘(ℝ,E)) e₁ q
    Γ (e₀.symm (e₀ q))=Γ (e₁.symm (e₁ q)) ∧
    (∀ u v : E,γ (D₁ (P u)) (D₁ (P v))=γ (D₀ u) (D₀ v)) ∧
    P (U₀ A)=U₁ A ∧ P (U₀ W)=U₁ W := by
  intro P D₀ D₁ U₀ U₁
  have hs₀ : MDifferentiableAt (𝓘(ℝ,E)) I e₀.symm (e₀ q) :=
    (I₀.contMDiffAt (e₀.open_target.mem_nhds (e₀.map_source S₀))).mdifferentiableAt (by simp)
  have hf₁ : MDifferentiableAt I (𝓘(ℝ,E)) e₁ (e₀.symm (e₀ q)) := by
    rw [e₀.left_inv S₀]
    exact (F₁.contMDiffAt (e₁.open_source.mem_nhds S₁)).mdifferentiableAt (by simp)
  have pay (u : E) : P u=U₁ (D₀ u) := by
    have C := mfderiv_comp_apply (e₀ q) hf₁ hs₀ (u : TangentSpace (𝓘(ℝ,E)) (e₀ q))
    rw [mfderiv_eq_fderiv,e₀.left_inv S₀] at C
    exact C
  have inv₀ (v : TangentSpace I q) : D₀ (U₀ v)=v :=
    c30rTod5_the_written_physical_angular_reader_and_its_native_manifold_inverse_have_inverse_differentials_even_in_distinct_written_models e₀ q S₀ F₀ I₀ v
  have inv₁ (v : TangentSpace I q) : D₁ (U₁ v)=v :=
    c30rTod5_the_written_physical_angular_reader_and_its_native_manifold_inverse_have_inverse_differentials_even_in_distinct_written_models e₁ q S₁ F₁ I₁ v
  refine ⟨?_,?_,?_,?_⟩
  · rw [e₀.left_inv S₀,e₁.left_inv S₁]
  · intro u v
    rw [pay u,pay v,inv₁ (D₀ u),inv₁ (D₀ v)]
  · rw [pay (U₀ A),inv₀ A]
  · rw [pay (U₀ W),inv₀ W]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_heterogeneous_angular_transition_moves_the_original_gamma_screen_and_both_physical_drifts_to_the_common_filling_model
