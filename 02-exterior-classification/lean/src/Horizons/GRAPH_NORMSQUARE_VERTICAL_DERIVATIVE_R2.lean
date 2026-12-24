import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_graph_normSquare_vertical_derivative
    (G : Cov2) (b : SpaceModel → ℝ) {x : SpaceModel}
    (hb : DifferentiableAt ℝ b x) :
    let y₀ := fluxBoxFrame 1 (by norm_num) (b x,x)
    let r := horizonActualGraphDefining b
    let k := chartGradient G r
    let Q := fun y => chartB G y (k y) (k y)
    DifferentiableAt ℝ k y₀ → DifferentiableAt ℝ Q y₀ →
    (∀ᶠ y in 𝓝 y₀, IsUnit (G y).det) →
    fderiv ℝ Q y₀ (eAxis 0) =
      fderiv ℝ r y₀ (fderiv ℝ k y₀ (eAxis 0)) := by
  dsimp only
  intro hk hQ hG
  let y₀ := fluxBoxFrame 1 (by norm_num) (b x,x)
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let Q := fun y => chartB G y (k y) (k y)
  let c := fun t : ℝ => y₀+t • eAxis 0
  have hc₀ : c 0 = y₀ := by simp [c]
  have hc : HasDerivAt c (eAxis 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add y₀
  have hProj (t : ℝ) : nullAreaGraphProjection (c t) = x := by
    rw [show c t = y₀+t • eAxis 0 by rfl,map_add,map_smul,
      horizon_graphProjection_axes.1,smul_zero,add_zero]
    exact (nullArea_fluxBoxFrame_one_coords (b x) x).2
  have hrC (t : ℝ) : fderiv ℝ r (c t) = fderiv ℝ r y₀ := by
    have hdb : HasFDerivAt b (fderiv ℝ b x) (nullAreaGraphProjection (c t)) :=
      (hProj t).symm ▸ hb.hasFDerivAt
    have h := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).hasFDerivAt.sub
      (hdb.comp (c t) nullAreaGraphProjection.hasFDerivAt)
    exact h.fderiv.trans (horizon_actual_graph_defining_fderiv b x hb).2.fderiv.symm
  have hE : Q ∘ c =ᶠ[𝓝 0] (fderiv ℝ r y₀) ∘ k ∘ c := by
    have hUnits : ∀ᶠ y in 𝓝 (c 0), IsUnit (G y).det := by rw [hc₀]; exact hG
    filter_upwards [hc.continuousAt.eventually hUnits] with t ht
    change chartB G (c t) (k (c t)) (k (c t)) = fderiv ℝ r y₀ (k (c t))
    rw [chartGradient_pair G r (c t) _ ht,hrC t]
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have h2 := (fderiv ℝ r y₀).hasFDerivAt.comp_hasDerivAt 0
    (hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm)
  exact h1.unique (h2.congr_of_eventuallyEq hE)

end
end EMClassification
#print axioms EMClassification.horizon_graph_normSquare_vertical_derivative
