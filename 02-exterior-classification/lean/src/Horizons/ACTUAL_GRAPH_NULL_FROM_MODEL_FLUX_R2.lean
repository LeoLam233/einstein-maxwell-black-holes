import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_HORIZON_SMOOTH_TEST_DETECTS_CONTINUOUS_DENSITY_R3
import TOD6_HORIZON_NULL_CONORMAL_READ
import TOD6_HORIZON_PAIR_GRAPH_COMMON_CUTOFF_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_actual_graph_null_of_full_model_flux_zero
    (G : Cov2) (b : SpaceModel → ℝ) (hb : ContDiff ℝ ∞ b) (hb₀ : b 0 = 0)
    {R : ℝ} (hR : 0 < R)
    (hM : ∀ x ∈ closedBall (0:SpaceTimeModel) R, (G x).det < 0)
    (hC : ContinuousOn (fun x : SpaceModel =>
      let z := fluxBoxFrame 1 (by norm_num) (b x,x)
      chartVolumeDensity G z *
        chartB G z (chartGradient G (horizonActualGraphDefining b) z)
          (chartGradient G (horizonActualGraphDefining b) z))
      {x | ‖fluxBoxFrame 1 (by norm_num) (b x,x)‖ < R/4})
    (hZero : ∀ f : SpaceTimeModel → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      let J := fluxBoxFrame 1 (by norm_num)
      let X := fun x : SpaceModel => J (b x,x)
      let ρ := chartVolumeDensity G ∘ X
      let Y := fun x => J.symm (chartGradient G f (X x))
      (∫ x, nullAreaGraphFluxDensity b ρ Y x) = 0) :
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let z := fluxBoxFrame 1 (by norm_num) (b x,x)
      chartB G z (chartGradient G (horizonActualGraphDefining b) z)
        (chartGradient G (horizonActualGraphDefining b) z) = 0 := by
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (b x,x)
  let r := horizonActualGraphDefining b
  let d := fun x : SpaceModel => chartVolumeDensity G (X x) *
    chartB G (X x) (chartGradient G r (X x)) (chartGradient G r (X x))
  have hX : Continuous X := J.continuous.comp (hb.continuous.prodMk continuous_id)
  have hX₀ : X 0 = 0 := by dsimp [X]; rw [hb₀]; exact J.map_zero
  obtain ⟨r₁,hr₁,hB₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hX.continuousAt.tendsto.eventually (by rw [hX₀]; exact ball_mem_nhds 0 (by linarith : 0 < R/4)))
  obtain ⟨χ,hχ,_,_,hχS,r₂,hr₂,hχOne⟩ := horizon_pair_graph_common_cutoff b b
    hb.continuous.continuousAt hb.continuous.continuousAt hb₀ hb₀ (half_pos hR)
  let ρ := min r₁ r₂
  let O := ball (0:SpaceModel) ρ
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  have hKb : closedBall (0:SpaceModel) ρ ⊆ {x | ‖X x‖ < R/4} := by
    intro x hx
    have h := hB₁ (closedBall_subset_closedBall (min_le_left r₁ r₂) hx)
    simpa only [mem_ball,dist_zero_right] using h
  have hD : ContinuousOn d (closedBall (0:SpaceModel) ρ) := hC.mono hKb
  have hDR : IntegrableOn d (closedBall (0:SpaceModel) ρ) volume :=
    hD.integrableOn_compact (isCompact_closedBall _ _)
  have hW (x : SpaceModel) (hx : x ∈ O) : (G (X x)).det < 0 := by
    apply hM
    rw [mem_closedBall,dist_zero_right]
    exact (hKb (ball_subset_closedBall hx)).le.trans (by linarith)
  have hI : LocallyIntegrableOn d O volume :=
    (hDR.mono_set ball_subset_closedBall).locallyIntegrableOn
  have hTest (ψ : SpaceModel → ℝ) (hψ : ContDiff ℝ ∞ ψ) (_ : HasCompactSupport ψ)
      (hS : tsupport ψ ⊆ O) : (∫ x, d x*ψ x) = 0 := by
    let f := fun y => r y*χ y*ψ (nullAreaGraphProjection y)
    have hCr : ContDiff ℝ ∞ r :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.sub
        (hb.comp nullAreaGraphProjection.contDiff)
    have hCf : ContDiff ℝ ∞ f := (hCr.mul hχ).mul (hψ.comp nullAreaGraphProjection.contDiff)
    have hSf : tsupport f ⊆ tsupport χ :=
      closure_minimal (fun y hy => subset_tsupport χ (fun h => hy (by simp [f,h]))) isClosed_closure
    have hf := hZero f hCf (hSf.trans (hχS.trans (closedBall_subset_closedBall (half_le_self hR.le))))
    rw [← hf]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hAt := (hχOne x (ball_subset_ball (min_le_right r₁ r₂) (hS hx))).1
      have hM₀ := (isUnit_iff_ne_zero.mpr (hW x (hS hx)).ne)
      simpa only [mul_comm (d x) (ψ x)] using
        (horizon_actual_graph_defining_test_flux G b ψ χ x
          (hb.differentiable (by norm_num) x) (hψ.differentiable (by norm_num) x) hAt hM₀).symm
    · have hψ₀ : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hN := notMem_tsupport_iff_eventuallyEq.mp hx
      have hP : nullAreaGraphProjection (X x) = x := (nullArea_fluxBoxFrame_one_coords (b x) x).2
      have hT : Tendsto nullAreaGraphProjection (𝓝 (X x)) (𝓝 x) := by
        rw [← hP]
        exact nullAreaGraphProjection.continuous.continuousAt.tendsto
      have hF₀ : f =ᶠ[𝓝 (X x)] 0 := by
        filter_upwards [hT.eventually hN] with y hy
        simp [f,hy]
      have hG := nullArea_chartGradient_zero_of_test_nhds (G:=G) hF₀
      change d x*ψ x = nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X)
        (fun y => J.symm (chartGradient G f (X y))) x
      rw [nullArea_graphFluxDensity_linear_read,hψ₀,hG,J.symm.map_zero]
      simp
  have hD₀ := horizon_written_smooth_tests_detect_continuous_density d isOpen_ball
    (hD.mono ball_subset_closedBall) hI hTest
  refine ⟨ρ,hρ,?_⟩
  intro x hx
  exact horizon_null_conormal_of_zero_density G r (X x) (hW x hx) (hD₀ hx)

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_null_of_full_model_flux_zero
