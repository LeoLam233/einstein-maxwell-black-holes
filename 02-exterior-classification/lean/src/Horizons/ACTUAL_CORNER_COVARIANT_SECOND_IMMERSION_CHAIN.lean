import TOD6_HORIZON_ACTUAL_HESSIAN_CHAIN_LOCAL_REPORT

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Covariant second differentiation reuses the same physical connection
under actual local reparameterization into the sheet. -/
theorem original_corner_covariant_second_immersion_chain_same_chart
    (G : Cov2) (a : F → SpaceTimeModel) (b : E → F) (X : E → SpaceTimeModel) (x u v : E)
    (ha : ContDiffAt ℝ ∞ a (b x)) (hb : ContDiffAt ℝ ∞ b x)
    (hEq : X =ᶠ[𝓝 x] a ∘ b)
    (hFirst : ∀ᶠ y in 𝓝 x, fderiv ℝ (a ∘ b) y =
      (fderiv ℝ a (b y)).comp (fderiv ℝ b y)) :
    immersionSecond G X x u v =
      immersionSecond G a (b x) (fderiv ℝ b x u) (fderiv ℝ b x v) +
        fderiv ℝ a (b x) (fderiv ℝ (fderiv ℝ b) x u v) := by
  have ha₂ : ContDiffAt ℝ (1+1) a (b x) := ha.of_le (by simp)
  have hb₂ : ContDiffAt ℝ (1+1) b x := hb.of_le (by simp)
  have hSecond := horizon_actual_full_hessian_comp_chain a b x u v ha₂ hb₂ hFirst
  obtain ⟨U,hEqU,hOpen,hxU⟩ := _root_.mem_nhds_iff.mp hEq
  have h1 : fderiv ℝ X =ᶠ[𝓝 x] fderiv ℝ (a ∘ b) := by
    filter_upwards [hOpen.mem_nhds hxU] with y hy
    have he : X =ᶠ[𝓝 y] a ∘ b := Filter.Eventually.mono
      (show ∀ᶠ w in 𝓝 y, w ∈ U from hOpen.mem_nhds hy) (fun _ hw => hEqU hw)
    exact he.fderiv_eq
  rw [immersionSecond_apply,immersionSecond_apply,hEq.self_of_nhds,hEq.fderiv_eq,h1.fderiv_eq,hSecond,
    hFirst.self_of_nhds]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply]
  abel

end
end EMClassification
#print axioms EMClassification.original_corner_covariant_second_immersion_chain_same_chart
