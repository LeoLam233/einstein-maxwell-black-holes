import TOD6_ACTUAL_HORIZON_METRIC_ON_COMMON_BOOST_BOX_R5
import TOD6_ACTUAL_HORIZON_EXCLUSION_ON_COMMON_BOOST_BOX_R2
import TOD6_HORIZON_BOOST_BOX_OF_FRAME_CONVERGENCE
import TOD6_ACTUAL_HORIZON_SCREEN_GRAM_LIMIT
import TOD6_ACTUAL_HORIZON_EXP_ABOVE_END_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- On the actual chart and in the physical chronological future of
the chosen end, one common subsequence produces a limiting upper
surface. It remains outside the DOC, and its full induced form is
that of a two-dimensional source surface with the null coordinate
suppressed. The target null axis has unit physical time pairing. -/
theorem actual_horizon_boost_upper_surface
    (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {p : M} (hpH : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    let G := coordTensor H.g p
    let z := e p
    ∃ O : Set SpaceTimeModel, O ⊆ e.target ∧
      ∃ A : ActualChartIVP G O z,
      ∃ Ω : Set SpaceModel, IsOpen Ω ∧ (0 : SpaceModel) ∈ Ω ∧
      ∃ U₀ V₀ K'₀ U'₀ V'₀ T₀ : SpaceTimeModel,
        HorizonScreenGram (chartB G z) T₀ K'₀ U'₀ V'₀ ∧
        let P := horizonScreenParameterCLM 0 U₀ V₀
        let P' := horizonScreenParameterCLM K'₀ U'₀ V'₀
        ∀ x ∈ Ω,
          (z,P x) ∈ A.domain ∧ (z,P' x) ∈ A.domain ∧
          e.symm (A.exp (z,P' x)) ∉ H.outside ∧
          ∀ a b, immersionMetric G (fun y => A.exp (z,P' y)) x a b =
            immersionMetric G (fun y => A.exp (z,P y)) x a b := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hpS
  obtain ⟨O,hO,hAbove,⟨A⟩⟩ := H.actual_horizon_exp_above_selected_end p hpI
  obtain ⟨σ,hσ,lam,hLam,L,K,U,V,K',U',V',K₀,U₀,V₀,K'₀,U'₀,V'₀,T₀,T',
    hT',hK,hU,hV,hK',hU',hV',hData⟩ :=
    H.actual_horizon_compact_boost_subsequence hpH hpI τ hτ hr
  have hτ' := hτ.comp hσ.tendsto_atTop
  have hr' := hr.comp hσ.tendsto_atTop
  have he := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hpS)
  have hw := he.tendsto.comp hr'
  have hG := H.actual_horizon_screen_gram_limit p hzT hw hT' hK' hU' hV'
    (hData.mono fun _ hh => hh.2.2.1)
  have hPhase := hData.mono (fun _ hh => And.intro hh.1 hh.2.2.2)
  obtain ⟨δ,hδ,hDom,hLim⟩ := horizon_boost_box_of_frame_convergence A hw hLam hK hU hV hK' hU' hV'
  let Ω : Set SpaceModel := Metric.ball 0 δ
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have h₀ : (0 : SpaceModel) ∈ Ω := Metric.mem_ball_self hδ
  have hB (x : SpaceModel) (hx : x ∈ Ω) (i : Fin 3) : |x i| < δ := by
    have hn : ‖x‖ < δ := by simpa only [Ω,Metric.mem_ball,dist_zero_right] using hx
    exact (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans_lt hn
  have hDom' := hDom.mono (fun _ hn x hx => hn x (hB x hx))
  have hLim' (x) (hx : x ∈ Ω) := hLim x (hB x hx)
  have hEq := H.actual_horizon_metric_on_common_boost_box p A hO (τ ∘ σ) hr' lam hLam L
    K U V K' U' V' K₀ U₀ V₀ K'₀ U'₀ V'₀ hK hU hV hK' hU' hV' hPhase Ω hΩ hDom' hLim'
  have hEx := H.actual_horizon_exclusion_on_common_boost_box xFar hFar p A hO hAbove (τ ∘ σ) hτ' hr'
    lam hLam L K U V K' U' V' K₀ U₀ V₀ K'₀ U'₀ V'₀ hK hU hV hK' hU' hV' hPhase Ω hDom' hLim'
  exact ⟨O,hO,A,Ω,hΩ,h₀,U₀,V₀,K'₀,U'₀,V'₀,T₀,hG,fun x hx =>
    ⟨(hLim' x hx).1,(hLim' x hx).2,hEx x hx,hEq x hx⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_upper_surface
