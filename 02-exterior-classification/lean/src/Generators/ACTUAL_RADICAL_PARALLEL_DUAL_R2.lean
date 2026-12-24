import TOD6_HORIZON_GENERATOR_ACTUAL_RADICAL_PROJECTION_COVARIANT_R2
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

open Set Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_actual_radical_continuous_projection
    {G : Cov2} {O : Set SpaceTimeModel} {c : ℝ → GeodesicState}
    (hc : TrueGeodesicArc G O c (Icc 0 1))
    (hB : ContinuousOn (chartB G) O) {K N : ℝ → SpaceTimeModel}
    (hK : ParallelAlong G c K) (hN : ParallelAlong G c N) :
    ContinuousOn (horizonRadicalTransportProjection G c K N) (Icc (0:ℝ) 1) := by
  have hX : ContinuousOn (fun t => (c t).1) (Icc 0 1) :=
    fun t ht => (hc.position_jet ht).continuousAt.continuousWithinAt
  have hMap : MapsTo (fun t => (c t).1) (Icc 0 1) O := fun _ ht => (hc _ ht).1
  have hB' := hB.comp hX hMap
  have hKN : ContinuousOn K (Icc (0:ℝ) 1) :=
    fun t ht => (hK t ht : HasDerivAt K _ t).continuousAt.continuousWithinAt
  have hNN : ContinuousOn N (Icc (0:ℝ) 1) :=
    fun t ht => (hN t ht : HasDerivAt N _ t).continuousAt.continuousWithinAt
  let S := ContinuousLinearMap.smulRightL ℝ SpaceTimeModel SpaceTimeModel
  have hL : ContinuousOn (fun t => chartB G (c t).1 (N t)) (Icc (0:ℝ) 1) :=
    hB'.clm_apply hNN
  have hSL : ContinuousOn (fun t => S (chartB G (c t).1 (N t))) (Icc (0:ℝ) 1) :=
    S.continuous.comp_continuousOn hL
  have hS := hSL.clm_apply hKN
  exact continuousOn_const.sub hS

theorem horizon_actual_parallel_radical_dual_exists
    {G : Cov2} {O : Set SpaceTimeModel} {c : ℝ → GeodesicState}
    (hc : TrueGeodesicArc G O c (Icc 0 1))
    (hΓ : ContinuousOn (chartGamma G) O)
    (hD : IsUnit (G (c 0).1).det)
    (hSym : ∀ u v, chartB G (c 0).1 u v = chartB G (c 0).1 v u)
    (K : ℝ → SpaceTimeModel) (hne : K 0 ≠ 0) :
    ∃ N : ℝ → SpaceTimeModel, ParallelAlong G c N ∧ chartB G (c 0).1 (N 0) (K 0) = 1 := by
  let B := chartB G (c 0).1
  have hNonnull : B (K 0) ≠ 0 := by
    intro h0
    have hI := horizon_chartB_injective_of_det G (c 0).1 hD
    exact hne (hI (h0.trans (map_zero B).symm))
  have hN : ∃ w : SpaceTimeModel, B (K 0) w ≠ 0 := by
    by_contra! hn
    exact hNonnull (ContinuousLinearMap.ext (fun x => hn x))
  obtain ⟨w,hw⟩ := hN
  let u := (B (K 0) w)⁻¹ • w
  obtain ⟨N,hN₀,hN'⟩ := hc.parallel_exists hΓ u
  refine ⟨N,hN',?_⟩
  rw [hN₀,hSym]
  change B (K 0) ((B (K 0) w)⁻¹ • w) = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]

end
end EMClassification
#print axioms EMClassification.horizon_actual_radical_continuous_projection
#print axioms EMClassification.horizon_actual_parallel_radical_dual_exists