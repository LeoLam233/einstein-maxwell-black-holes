import TOD6_HORIZON_GENERATOR_LINEAR_TRANSPORT_UNIQUE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_generator_parallel_radial_constant_factor
    (G : Cov2) (c : ℝ → GeodesicState) (K W : ℝ → SpaceTimeModel) (κ : ℝ)
    (hA : ContinuousOn (fun t => chartGamma G (c t).1 (c t).2) (Icc (0:ℝ) 1))
    (hK : ParallelAlong G c K) (hW : ParallelAlong G c W)
    (h0 : W 0 = κ • K 0) :
    ∀ t ∈ Icc (0:ℝ) 1, W t = κ • K t := by
  let A := fun t => -(chartGamma G (c t).1 (c t).2)
  let V := fun t => κ • K t
  have hW' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt W (A t (W t)) t := by
    simpa only [CovDerivAt,A,zero_sub,neg_apply] using hW t ht
  have hV (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt V (A t (V t)) t := by
    have hk : HasDerivAt K (A t (K t)) t := by
      simpa only [CovDerivAt,A,zero_sub,neg_apply] using hK t ht
    change HasDerivAt V (A t (κ • K t)) t
    rw [map_smul]
    exact hk.const_smul κ
  exact horizon_generator_linear_transport_unique A W V hA.neg hW' hV h0

end
end EMClassification
#print axioms EMClassification.horizon_generator_parallel_radial_constant_factor
