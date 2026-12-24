import TOD6_ACTUAL_HORIZON_BOOST_UPPER_SURFACE_R7
import TOD6_HORIZON_UPPER_SURFACE_ORIENTED_PROJECTION_R3
import TOD6_ACTUAL_VISIBLE_HORIZON_BOUNDED_GRAPH
import TOD6_HORIZON_LOCAL_UPPER_GRAPH_PARAMETRIZED
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_recurrent_horizon_bounded_parametrized_upper_graph
    (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {p : M} (hpH : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    let z := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∃ b : SpaceModel → ℝ, ∃ C : NNReal, LipschitzWith C b ∧ b 0 = 0 ∧
      (∃ d > 0, ∀ y, b y ∈ Icc (-d) d) ∧
      chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 ∧
      (∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
        e.symm (z+L (fluxBoxFrame 1 (by norm_num) u)) ∈ H.outside ↔ u.1 < b u.2) ∧
    ∃ O : Set SpaceTimeModel, O ⊆ e.target ∧
    ∃ A : ActualChartIVP (coordTensor H.g p) O z,
    ∃ Ω : Set SpaceModel, IsOpen Ω ∧ (0 : SpaceModel) ∈ Ω ∧
    ∃ U V K' U' V' T : SpaceTimeModel,
    HorizonScreenGram (chartB (coordTensor H.g p) z) T K' U' V' ∧
    let P := horizonScreenParameterCLM 0 U V
    let P' := horizonScreenParameterCLM K' U' V'
    let W := fun y => A.exp (z,P' y)
    let W' := fun y => L.symm (W y-z)
    (∀ x ∈ Ω, (z,P x) ∈ A.domain ∧ (z,P' x) ∈ A.domain ∧
      e.symm (W x) ∉ H.outside ∧
      ∀ a b, immersionMetric (coordTensor H.g p) W x a b =
        immersionMetric (coordTensor H.g p) (fun y => A.exp (z,P y)) x a b) ∧
    ∃ J : OpenPartialHomeomorph SpaceModel SpaceModel,
      (J : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ W' ∧
      (0 : SpaceModel) ∈ J.source ∧ J 0 = 0 ∧
    ∃ w : SpaceModel → ℝ, w = (fun y => W' (J.symm y) 0) ∧
      ContDiffAt ℝ (1+1) w 0 ∧ w 0 = b 0 ∧
      (∀ y ∈ J.target, W' (J.symm y) = fluxBoxFrame 1 (by norm_num) (w y,y)) ∧
      ∀ᶠ y in 𝓝 0, b y ≤ w y := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  obtain ⟨L,b,K,hLip,hb,hBound,hTime,hSide⟩ := H.actual_visible_future_horizon_DOC_bounded_graph hpH hpI
  obtain ⟨O,hO,A,Ω,hΩ,h₀,U,V,K',U',V',T,hG,hSurf⟩ :=
    H.actual_horizon_boost_upper_surface xFar hFar hpH hpI τ hτ hr
  let P := horizonScreenParameterCLM K' U' V'
  let W := fun y => A.exp (z,P y)
  let W' := fun y => L.symm (W y-z)
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun u : ℝ × SpaceModel => e.symm (z+L (J u))
  have hSym := chartB_symm H.g H.lorentz p z
  obtain ⟨hW₀,hW',hI⟩ :=
    horizon_actual_upper_surface_oriented_projection A L hSym hTime T K' U' V' hG
  have hOff : ∀ᶠ x : SpaceModel in 𝓝 0,
      X (W' x 0,nullAreaGraphProjection (W' x)) ∉ H.outside := by
    filter_upwards [hΩ.mem_nhds h₀] with x hx
    have h := (hSurf x hx).2.2.1
    change e.symm (W x) ∉ H.outside at h
    have hJ : J (W' x 0,nullAreaGraphProjection (W' x)) = W' x := by
      exact nullAreaSpaceTime_vertical_base (W' x)
    change e.symm (z+L (J _)) ∉ H.outside
    rw [hJ,show L (W' x) = W x-z from L.apply_symm_apply _]
    have hBack : z+(W x-z) = W x := by abel
    rwa [hBack]
  exact ⟨L,b,K,hLip,hb,hBound,hTime,hSide,O,hO,A,Ω,hΩ,h₀,U,V,K',U',V',T,hG,hSurf,
    horizon_local_upper_graph_parametrized X b W' hW₀ hb hW' hI hSide hOff⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_recurrent_horizon_bounded_parametrized_upper_graph
