import TOD6_HORIZON_GENERATOR_ACTUAL_SCREEN_CLOCK_JACOBI_RADICAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_RADICAL_PARALLEL_DUAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The screen-Jacobi comparison requires no extra chosen parallel
dual. The actual metric's nondegeneracy and ambient transport
construct it on the same physical screen geodesic. -/
theorem horizon_original_screen_clock_jacobi_radical_without_dual_input
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (hG : RegularSpray G O) (hM : RegularWrittenMetric G O)
    (hSym : ∀ x i j, G x i j = G x j i)
    (l : ℝ → GeodesicState) (w : GeodesicState)
    (h0 : l 0 ∈ A.domain) (hl : HasDerivAt l w 0)
    (K : ℝ → SpaceTimeModel) (R : ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (hK : ParallelAlong G (A.unitArc (l 0)) K) (hK0 : K 0 ≠ 0)
    (hJ₀ : ∃ a : ℝ, w.1 = a • K 0)
    (hU₀ : ∃ a : ℝ, covVariation G (l 0) w = a • K 0)
    (hConn : ∀ t ∈ Icc (0:ℝ) 1, MetricConnectionAt G (A.unitArc (l 0) t).1)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, R t v =
      -chartR G (A.unitArc (l 0) t).1 v (A.unitArc (l 0) t).2 (A.unitArc (l 0) t).2)
    (hRad : ∀ t ∈ Icc (0:ℝ) 1, ∃ b : ℝ, R t (K t) = b • K t)
    (hcontR : ContinuousOn R (Icc (0:ℝ) 1))
    (hΓ : ContinuousOn (chartGamma G) O) (hB : ContinuousOn (chartB G) O) :
    ∃ a : ℝ, HasDerivAt (fun s => A.exp (l s)) (a • K 1) 0 := by
  let c := A.unitArc (l 0)
  have hc : TrueGeodesicArc G O c (Icc 0 1) :=
    fun t ht => A.unitArc_true h0 t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
  have hc0 : (c 0).1 ∈ O := (hc 0 ⟨le_rfl,by norm_num⟩).1
  obtain ⟨_,hD,hS⟩ := hM _ hc0
  obtain ⟨N,hN,hKN⟩ := horizon_actual_parallel_radical_dual_exists hc hΓ
    (isUnit_iff_ne_zero.mpr hD) hS K hK0
  have hPair : chartB G (l 0).1 (N 0) (K 0) = 1 := by
    rwa [show c 0 = l 0 from A.unitArc_zero (l 0)] at hKN
  have hx : ContinuousOn (fun t => (c t).1) (Icc (0:ℝ) 1) :=
    fun t ht => (hc.position_jet ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun t => (c t).2) (Icc (0:ℝ) 1) :=
    fun t ht => (hc.velocity_jet ht).continuousAt.continuousWithinAt
  have hΓ' : ContinuousOn (fun t => chartGamma G (c t).1 (c t).2) (Icc (0:ℝ) 1) :=
    (hΓ.comp hx (fun t ht => (hc t ht).1)).clm_apply hv
  exact horizon_original_screen_clock_jacobi_radical A hG hM hSym l w h0 hl K N R hK hN
    hPair hJ₀ hU₀ hConn hR hRad hcontR hΓ' (horizon_actual_radical_continuous_projection hc hB hK hN)

end
end EMClassification
#print axioms EMClassification.horizon_original_screen_clock_jacobi_radical_without_dual_input