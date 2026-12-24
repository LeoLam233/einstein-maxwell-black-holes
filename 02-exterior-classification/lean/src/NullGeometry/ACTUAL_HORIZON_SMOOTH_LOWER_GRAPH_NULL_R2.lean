import TOD6_HORIZON_ACTUAL_GRAPH_NULL_FROM_MODEL_FLUX_R2
import TOD6_HORIZON_ACTUAL_MODEL_FLUX_GERM_CONGR_R2
import TOD6_HORIZON_ACTUAL_CONORMAL_DENSITY_CONTINUOUS_R3
import TOD6_HORIZON_ACTUAL_SMOOTH_GRAPH_GERM_EXTENSION_R2
import TOD6_ACTUAL_LOWER_GRAPH_MODEL_TEST_FLUX_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Once regularity is available on the actual lower graph, the
original zero distribution gives its physical nullness by testing
with the defining function, not by imposing the eikonal condition. -/
theorem actual_horizon_smooth_lower_graph_null
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {P : Set M} (hP : MeasurableSet P) {V : Set M} {R : ℝ} (hR : 0 < R)
    (b : SpaceModel → ℝ) (hb₀ : b 0 = 0)
    {C : NNReal} (hLip : LipschitzWith C b) {d₀ d₁ : ℝ} (hBound : ∀ y, b y ∈ Icc d₀ d₁)
    {O : Set SpaceModel} (hO : IsOpen O) (hO₀ : 0 ∈ O) (hb : ContDiffOn ℝ ∞ b O) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let K := closedBall (0 : SpaceTimeModel) R
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    (∀ y ∈ K, F y ∈ e.target) →
    (∀ y ∈ K, X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) →
    X '' K ⊆ V →
    (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution P φ = 0) →
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let y := fluxBoxFrame 1 (by norm_num) (b x,x)
      let q := chartGradient G (horizonActualGraphDefining b) y
      chartB G y q q = 0 := by
  dsimp only
  intro hMap hSide hV hZero
  let e := extChartAt STModel p
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  obtain ⟨r₀,hr₀,b',hb',hEq,hDer⟩ := horizon_actual_smooth_graph_germ_extension b hO hO₀ hb
  have hb'₀ : b' 0 = 0 := (hEq (mem_closedBall_self hr₀.le)).trans hb₀
  have hπ : ∀ᶠ y : SpaceTimeModel in 𝓝 0, nullAreaGraphProjection y ∈ ball 0 r₀ := by
    have hT := nullAreaGraphProjection.continuous.continuousAt (x:=(0:SpaceTimeModel)).tendsto
    rw [map_zero] at hT
    exact hT.eventually (ball_mem_nhds 0 hr₀)
  obtain ⟨δ,hδ,hπB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hπ
  let s := min (R/2) δ
  have hs : 0 < s := lt_min (half_pos hR) hδ
  have hsR : closedBall (0:SpaceTimeModel) s ⊆ closedBall 0 R :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hR.le))
  have hsδ : closedBall (0:SpaceTimeModel) s ⊆ closedBall 0 δ :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hG (y : SpaceTimeModel) (hy : y ∈ closedBall 0 s) : (G y).det < 0 :=
    nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p (hMap y (hsR hy)))
  have hC := horizon_actual_affine_conormal_density_continuousOn H.g H.g_smooth H.lorentz
    p z L b' hb' (O:={x | ‖fluxBoxFrame 1 (by norm_num) (b' x,x)‖ < s/4})
    (fun x hx => hMap _ (hsR (by
      rw [mem_closedBall,dist_zero_right]
      exact hx.le.trans (by linarith))))
  have hZ' (f : SpaceTimeModel → ℝ) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ closedBall 0 s) :
      let J := fluxBoxFrame 1 (by norm_num)
      let X := fun x : SpaceModel => J (b' x,x)
      let ρ := chartVolumeDensity G ∘ X
      let Y := fun x => J.symm (chartGradient G f (X x))
      (∫ x, nullAreaGraphFluxDensity b' ρ Y x) = 0 := by
    dsimp only
    obtain ⟨φ,hφ,hφK,hφV,_,hφRead⟩ := H.actual_horizon_lower_graph_model_test_flux
      p z L hP hR b hLip hBound f hf
      (hfs.trans (closedBall_subset_closedBall (min_le_left _ _))) hMap hSide hV
    have hM := hZero φ hφ hφK hφV
    rw [hφRead] at hM
    refine (horizon_actual_graph_model_flux_germ_congr G b' b f
      (hEq.mono ball_subset_closedBall) hDer ?_).trans hM
    rintro _ ⟨y,hy,rfl⟩
    exact hπB (hsδ (hfs hy))
  obtain ⟨r',hr',hNull⟩ :=
    horizon_actual_graph_null_of_full_model_flux_zero G b' hb' hb'₀ hs hG hC hZ'
  refine ⟨min r' r₀,lt_min hr' hr₀,?_⟩
  intro x hx
  have hx₀ := ball_subset_ball (min_le_right r' r₀) hx
  have hx' := ball_subset_ball (min_le_left r' r₀) hx
  have he := hEq (ball_subset_closedBall hx₀)
  let Y := fluxBoxFrame 1 (by norm_num) (b x,x)
  have hY : nullAreaGraphProjection Y = x := (nullArea_fluxBoxFrame_one_coords (b x) x).2
  have hT : Tendsto nullAreaGraphProjection (𝓝 Y) (𝓝 x) := by
    rw [← hY]
    exact nullAreaGraphProjection.continuous.continuousAt.tendsto
  have hDef : horizonActualGraphDefining b' =ᶠ[𝓝 Y] horizonActualGraphDefining b := by
    filter_upwards [hT.eventually (isOpen_ball.eventually_mem hx₀)] with y hy
    simp only [horizonActualGraphDefining,hEq (ball_subset_closedBall hy)]
  have h := hNull x hx'
  rw [he] at h
  have hGrad : chartGradient G (horizonActualGraphDefining b') Y =
      chartGradient G (horizonActualGraphDefining b) Y := by
    unfold chartGradient chartPartial
    rw [hDef.fderiv_eq]
  change chartB G Y (chartGradient G (horizonActualGraphDefining b) Y)
    (chartGradient G (horizonActualGraphDefining b) Y) = 0
  rw [← hGrad]
  exact h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_smooth_lower_graph_null
