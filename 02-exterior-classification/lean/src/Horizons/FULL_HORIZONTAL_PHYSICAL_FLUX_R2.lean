import TOD6_HORIZON_GRAPH_FLUX_FOR_CUT_BASE_TEST_R2
import TOD6_HORIZON_PAIR_GRAPH_COMMON_CUTOFF_R3
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

def horizonPhysicalGraphA (G : Cov2) (x : SpaceModel) (i : Fin 3) (t : ℝ) (j : Fin 3) :=
  let y := fluxBoxFrame 1 (by norm_num) (t,x)
  chartVolumeDensity G y * ((G y)⁻¹) j.succ i.succ

def horizonPhysicalGraphC (G : Cov2) (x : SpaceModel) (i : Fin 3) (t : ℝ) :=
  let y := fluxBoxFrame 1 (by norm_num) (t,x)
  Neg.neg (chartVolumeDensity G y * ((G y)⁻¹) 0 i.succ)

theorem horizon_full_physical_graph_horizontal_flux
    (G : Cov2) (b : SpaceModel → ℝ) (χ : SpaceTimeModel → ℝ) (ψ : SpaceModel → ℝ)
    (hψ : Differentiable ℝ ψ)
    (hχ : ∀ x ∈ tsupport ψ,
      ∀ᶠ y in 𝓝 (fluxBoxFrame 1 (by norm_num) (b x,x)), χ y = 1) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (b y,y)
    let φ := fun z => χ z*ψ (nullAreaGraphProjection z)
    let ρ := chartVolumeDensity G ∘ X
    let V := fun y => J.symm (chartGradient G φ (X y))
    let A := horizonPhysicalGraphA G
    let C := horizonPhysicalGraphC G
    let db := fun x i => fderiv ℝ b x (nullAreaWrittenAxis i)
    let dψ := fun x i => fderiv ℝ ψ x (nullAreaWrittenAxis i)
    (∫ x, nullAreaGraphFluxDensity b ρ V x) =
      -(∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, A x i (b x) j * db x j)+C x i (b x))*dψ x i) := by
  dsimp only
  rw [← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact horizon_graph_flux_for_cut_base_test G b χ ψ x (hψ x) (hχ x hx)
  · let J := fluxBoxFrame 1 (by norm_num)
    let Y := J (b x,x)
    have hRead : nullAreaGraphProjection Y = x := (nullArea_fluxBoxFrame_one_coords (b x) x).2
    have hz : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hD : fderiv ℝ ψ x = 0 := hz.fderiv_eq.trans (fderiv_const_apply _)
    have hφ : (fun z => χ z*ψ (nullAreaGraphProjection z)) =ᶠ[𝓝 Y] 0 := by
      have hC : Tendsto nullAreaGraphProjection (𝓝 Y) (𝓝 x) := by
        rw [← hRead]
        exact nullAreaGraphProjection.continuous.continuousAt.tendsto
      filter_upwards [hC.eventually hz] with y hy
      simp [hy]
    have hG := nullArea_chartGradient_zero_of_test_nhds (G:=G) hφ
    change nullAreaGraphFluxDensity b _ (fun y => J.symm (chartGradient G
      (fun z => χ z*ψ (nullAreaGraphProjection z)) (J (b y,y)))) x = _
    rw [nullArea_graphFluxDensity_linear_read]
    simp [Y,hG,hD]

end
end EMClassification
#print axioms EMClassification.horizon_full_physical_graph_horizontal_flux