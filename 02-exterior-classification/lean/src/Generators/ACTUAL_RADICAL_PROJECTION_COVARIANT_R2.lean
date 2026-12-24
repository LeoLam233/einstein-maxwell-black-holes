import TOD6_HORIZON_GENERATOR_JACOBI_QUOTIENT
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

def horizonRadicalTransportProjection (G : Cov2) (c : ℝ → GeodesicState)
    (K N : ℝ → SpaceTimeModel) (t : ℝ) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  horizonScreenQuotientRead (K t) (chartB G (c t).1 (N t))

theorem horizon_actual_radical_projection_covariant_derivative
    {G : Cov2} {O : Set SpaceTimeModel} {c : ℝ → GeodesicState}
    (hc : TrueGeodesicArc G O c (Icc 0 1)) (hG : RegularWrittenMetric G O)
    (hSym : ∀ x i j, G x i j = G x j i)
    {K N J : ℝ → SpaceTimeModel} {U : SpaceTimeModel} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (hK : CovDerivAt G c K 0 t) (hN : CovDerivAt G c N 0 t)
    (hJ : CovDerivAt G c J U t) :
    CovDerivAt G c (fun s => horizonRadicalTransportProjection G c K N s (J s))
      (horizonRadicalTransportProjection G c K N t U) t := by
  let ℓ := fun s => chartB G (c s).1 (N s)
  let a := fun s => ℓ s (J s)
  let Γ := chartGamma G (c t).1 (c t).2
  have ha := hc.cov_pairing hG hSym ht hN hJ
  have ha' : HasDerivAt a (ℓ t U) t := by simpa only [ℓ,a,map_zero,zero_apply,zero_add] using ha
  have hk' : HasDerivAt K (-Γ (K t)) t := by simpa only [CovDerivAt,Γ,zero_sub] using hK
  have hj' : HasDerivAt J (U-Γ (J t)) t := hJ
  have h := hj'.sub (ha'.smul hk')
  unfold CovDerivAt
  change HasDerivAt (fun s => J s-a s • K s)
    (horizonRadicalTransportProjection G c K N t U - Γ (J t-a t • K t)) t
  apply h.congr_deriv
  change (U-Γ (J t))-(a t • (-Γ (K t))+ℓ t U • K t) =
    (U-ℓ t U • K t)-Γ (J t-a t • K t)
  rw [map_sub,map_smul,smul_neg]
  abel

end
end EMClassification
#print axioms EMClassification.horizon_actual_radical_projection_covariant_derivative