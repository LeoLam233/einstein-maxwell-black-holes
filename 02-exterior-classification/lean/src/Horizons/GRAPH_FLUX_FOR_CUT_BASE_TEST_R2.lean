import TOD6_HORIZON_GRAPH_HORIZONTAL_FLUX_EXPAND_R3
import TOD6_HORIZON_GRAPH_TEST_LOCAL_DERIVATIVE
import TOD6_WEIGHTED_GRAPH_DENSITY_READ_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_graphProjection_axes :
    nullAreaGraphProjection (eAxis 0) = 0 ∧
      ∀ i : Fin 3, nullAreaGraphProjection (eAxis i.succ) = nullAreaWrittenAxis i := by
  constructor
  · ext i
    rw [nullAreaGraphProjection_apply]
    simp [eAxis,Fin.succ_ne_zero]
  · intro i
    ext j
    rw [nullAreaGraphProjection_apply]
    simp [eAxis,nullAreaWrittenAxis,Fin.succ_inj]

/-- At a true physical graph trace, a cut-off test equal to one
vertically reads only the derivative of its original base factor. -/
theorem horizon_graph_flux_for_cut_base_test
    (G : Cov2) (b : SpaceModel → ℝ) (χ : SpaceTimeModel → ℝ) (ψ : SpaceModel → ℝ)
    (x : SpaceModel) (hψ : DifferentiableAt ℝ ψ x)
    (hχ : ∀ᶠ y in 𝓝 (fluxBoxFrame 1 (by norm_num) (b x,x)), χ y = 1) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (b y,y)
    let φ := fun z => χ z*ψ (nullAreaGraphProjection z)
    let ρ := chartVolumeDensity G ∘ X
    let V := fun y => J.symm (chartGradient G φ (X y))
    let A := fun i j : Fin 3 => chartVolumeDensity G (X x) * ((G (X x))⁻¹) i.succ j.succ
    let C := fun j : Fin 3 => -(chartVolumeDensity G (X x) * ((G (X x))⁻¹) 0 j.succ)
    let db := fun i => fderiv ℝ b x (nullAreaWrittenAxis i)
    let dψ := fun i => fderiv ℝ ψ x (nullAreaWrittenAxis i)
    nullAreaGraphFluxDensity b ρ V x =
      -(∑ j : Fin 3, ((∑ i : Fin 3, A i j * db i)+C j)*dψ j) := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let φ := fun z => χ z*ψ (nullAreaGraphProjection z)
  let Z := X x
  have hProj : nullAreaGraphProjection Z = x :=
    (nullArea_fluxBoxFrame_one_coords (b x) x).2
  have hLocal := horizon_graph_test_local_derivative χ ψ Z hχ
  have hD : HasFDerivAt (ψ ∘ nullAreaGraphProjection)
    ((fderiv ℝ ψ x).comp nullAreaGraphProjection) Z := by
    have h : HasFDerivAt ψ (fderiv ℝ ψ x) (nullAreaGraphProjection Z) := hProj.symm ▸ hψ.hasFDerivAt
    exact h.comp Z nullAreaGraphProjection.hasFDerivAt
  have h0 : chartPartial φ Z 0 = 0 := by
    rw [chartPartial,hLocal,hD.fderiv,ContinuousLinearMap.comp_apply,horizon_graphProjection_axes.1,map_zero]
  have hsp (i : Fin 3) : chartPartial φ Z i.succ = fderiv ℝ ψ x (nullAreaWrittenAxis i) := by
    rw [chartPartial,hLocal,hD.fderiv,ContinuousLinearMap.comp_apply,horizon_graphProjection_axes.2]
  have h := horizon_graph_horizontal_flux_expand G φ Z
    (fun i => fderiv ℝ b x (nullAreaWrittenAxis i)) (fun i => fderiv ℝ ψ x (nullAreaWrittenAxis i))
    h0 hsp
  change nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X)
    (fun y => J.symm (chartGradient G φ (X y))) x = _
  unfold nullAreaGraphFluxDensity
  dsimp only [J,Function.comp_apply]
  rw [(nullArea_fluxBoxFrame_one_symm_coords (chartGradient G φ (X x))).1]
  simp_rw [(nullArea_fluxBoxFrame_one_symm_coords (chartGradient G φ (X x))).2]
  exact h

end
end EMClassification
#print axioms EMClassification.horizon_graphProjection_axes
#print axioms EMClassification.horizon_graph_flux_for_cut_base_test