import TOD6_HORIZON_GENERATOR_ACTUAL_COVARIANT_JACOBI_RADICAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_INITIAL_JACOBI_JET
import RAY_ACTUAL_JACOBI_READ_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The time derivative of the actual written screen exponential is
radical. Its Jacobi field is the derivative of the original IVP in
the actual launch-clock direction, not a freely chosen field. -/
theorem horizon_original_screen_clock_jacobi_radical
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (hG : RegularSpray G O) (hM : RegularWrittenMetric G O)
    (hSym : ∀ x i j, G x i j = G x j i)
    (l : ℝ → GeodesicState) (w : GeodesicState)
    (h0 : l 0 ∈ A.domain) (hl : HasDerivAt l w 0)
    (K N : ℝ → SpaceTimeModel) (R : ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (hK : ParallelAlong G (A.unitArc (l 0)) K) (hN : ParallelAlong G (A.unitArc (l 0)) N)
    (hPair : chartB G (l 0).1 (N 0) (K 0) = 1)
    (hJ₀ : ∃ a : ℝ, w.1 = a • K 0)
    (hU₀ : ∃ a : ℝ, covVariation G (l 0) w = a • K 0)
    (hConn : ∀ t ∈ Icc (0:ℝ) 1, MetricConnectionAt G (A.unitArc (l 0) t).1)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, R t v =
      -chartR G (A.unitArc (l 0) t).1 v (A.unitArc (l 0) t).2 (A.unitArc (l 0) t).2)
    (hRad : ∀ t ∈ Icc (0:ℝ) 1, ∃ b : ℝ, R t (K t) = b • K t)
    (hcontR : ContinuousOn R (Icc (0:ℝ) 1))
    (hcontΓ : ContinuousOn (fun t => chartGamma G (A.unitArc (l 0) t).1 (A.unitArc (l 0) t).2)
      (Icc (0:ℝ) 1))
    (hcontP : ContinuousOn (horizonRadicalTransportProjection G (A.unitArc (l 0)) K N)
      (Icc (0:ℝ) 1)) :
    ∃ a : ℝ, HasDerivAt (fun s => A.exp (l s)) (a • K 1) 0 := by
  obtain ⟨W,hW,hVar⟩ := A.unit_variation hG h0 w
  have hDomain : ∀ᶠ s in 𝓝 (0:ℝ), l s ∈ A.domain :=
    hl.continuousAt.eventually (A.domain_open.eventually_mem h0)
  have hT : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr (by norm_num)
  have hZ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr (by norm_num)
  let c := A.unitArc (l 0)
  have hc : TrueGeodesicArc G O c (Icc 0 1) :=
    fun t ht => A.unitArc_true h0 t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
  have hw0 : W 0 = w := by
    apply (hVar l rfl hl 0 hZ).unique
    apply hl.congr_of_eventuallyEq
    exact hDomain.mono (fun s hs => A.unitArc_zero (x:=l s))
  have hJ (t : ℝ) (ht : t ∈ Icc 0 1) := hW.covariant hc hG t ht (hConn t ht)
  have hPair' : chartB G (c 0).1 (N 0) (K 0) = 1 := by rwa [show c 0 = l 0 from A.unitArc_zero (l 0)]
  have hRadJ := horizon_generator_actual_covariant_jacobi_radical hc hM hSym K N
    (fun t => (W t).1) (fun t => covVariation G (c t) (W t)) R hK hN hPair'
    (fun t ht => (hJ t ht).1) (fun t ht => by rw [hR t ht]; exact (hJ t ht).2)
    hRad hcontR hcontΓ hcontP (by simpa only [hw0] using hJ₀)
    (by simpa only [hw0,show c 0 = l 0 from A.unitArc_zero (l 0)] using hU₀)
  obtain ⟨a,ha⟩ := hRadJ 1 hT
  refine ⟨a,?_⟩
  rw [← ha]
  have hEnd : HasDerivAt (fun s => (A.unitArc (l s) 1).1) (W 1).1 0 :=
    (hVar l rfl hl 1 hT).fst
  apply hEnd.congr_of_eventuallyEq
  exact hDomain.mono (fun s hs => (A.unitArc_one hs).symm)

end
end EMClassification
#print axioms EMClassification.horizon_original_screen_clock_jacobi_radical