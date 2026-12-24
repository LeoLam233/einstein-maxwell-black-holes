import TOD6_HORIZON_GENERATOR_ACTUAL_RADICAL_PROJECTION_COVARIANT_R2
import TOD6_HORIZON_GENERATOR_LINEAR_TRANSPORT_UNIQUE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Covariant Jacobi invariance of the real radical, using a parallel
dual vector to project out the null line. No choice of a globally
trivial screen plane is assumed. -/
theorem horizon_generator_actual_covariant_jacobi_radical
    {G : Cov2} {O : Set SpaceTimeModel} {c : ℝ → GeodesicState}
    (hc : TrueGeodesicArc G O c (Icc 0 1)) (hG : RegularWrittenMetric G O)
    (hSym : ∀ x i j, G x i j = G x j i)
    (K N J U : ℝ → SpaceTimeModel) (R : ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (hK : ParallelAlong G c K) (hN : ParallelAlong G c N)
    (hPair : chartB G (c 0).1 (N 0) (K 0) = 1)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, CovDerivAt G c J (U t) t)
    (hU : ∀ t ∈ Icc (0:ℝ) 1, CovDerivAt G c U (R t (J t)) t)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, ∃ b : ℝ, R t (K t) = b • K t)
    (hcontR : ContinuousOn R (Icc (0:ℝ) 1))
    (hcontΓ : ContinuousOn (fun t => chartGamma G (c t).1 (c t).2) (Icc (0:ℝ) 1))
    (hcontP : ContinuousOn (horizonRadicalTransportProjection G c K N) (Icc (0:ℝ) 1))
    (hJ₀ : ∃ a : ℝ, J 0 = a • K 0)
    (hU₀ : ∃ a : ℝ, U 0 = a • K 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ∃ a : ℝ, J t = a • K t := by
  let P := horizonRadicalTransportProjection G c K N
  let Γ := fun t => chartGamma G (c t).1 (c t).2
  let I := Icc (0:ℝ) 1
  let D₁ := ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let D₂ := ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  let F := fun t => ((-Γ t).comp D₁ + D₂).prod (((P t).comp (R t)).comp D₁+(-Γ t).comp D₂)
  let W := fun t => (P t (J t),P t (U t))
  let Z : ℝ → SpaceTimeModel × SpaceTimeModel := fun _ => 0
  have hn (t : ℝ) (ht : t ∈ I) : chartB G (c t).1 (N t) (K t) = 1 :=
    (hc.parallel_pairing hG hSym hN hK ht).trans hPair
  have hF : ContinuousOn F I := by
    have h₁ : ContinuousOn (fun t => (-Γ t).comp D₁) I :=
      hcontΓ.neg.clm_comp continuousOn_const
    have h₂ : ContinuousOn (fun t => (-Γ t).comp D₂) I :=
      hcontΓ.neg.clm_comp continuousOn_const
    have h₃ : ContinuousOn (fun t => ((P t).comp (R t)).comp D₁) I :=
      (hcontP.clm_comp hcontR).clm_comp continuousOn_const
    unfold F
    let A := (ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=SpaceTimeModel × SpaceTimeModel) (F:=SpaceTimeModel) (G:=SpaceTimeModel) ℝ)
    exact A.continuous.comp_continuousOn ((h₁.add continuousOn_const).prodMk (h₃.add h₂))
  have hW (t : ℝ) (ht : t ∈ I) : HasDerivAt W (F t (W t)) t := by
    have hJ' := horizon_actual_radical_projection_covariant_derivative hc hG hSym ht
      (hK t ht) (hN t ht) (hJ t ht)
    have hU' := horizon_actual_radical_projection_covariant_derivative hc hG hSym ht
      (hK t ht) (hN t ht) (hU t ht)
    have hr : P t (R t (J t)) = P t (R t (P t (J t))) :=
      horizon_screen_quotient_transport (K t) (J t) (chartB G (c t).1 (N t))
        (hn t ht) (R t) (hR t ht)
    unfold CovDerivAt at hJ' hU'
    have h := hJ'.prodMk hU'
    apply h.congr_deriv
    change (P t (U t)-Γ t (P t (J t)),P t (R t (J t))-Γ t (P t (U t))) =
      (-Γ t (P t (J t))+P t (U t),P t (R t (P t (J t))) + -Γ t (P t (U t)))
    rw [hr]
    exact Prod.ext (by abel) (by abel)
  have hZ (t : ℝ) (_ht : t ∈ I) : HasDerivAt Z (F t (Z t)) t := by
    simp only [Z,map_zero]
    exact hasDerivAt_const t 0
  have h0 : W 0 = Z 0 := by
    have h := hn 0 ⟨le_rfl,by norm_num⟩
    exact Prod.ext ((horizon_screen_quotient_zero_iff (K 0) (J 0)
      (chartB G (c 0).1 (N 0)) h).mpr hJ₀)
      ((horizon_screen_quotient_zero_iff (K 0) (U 0)
      (chartB G (c 0).1 (N 0)) h).mpr hU₀)
  intro t ht
  have hw := horizon_generator_linear_transport_unique F W Z hF hW hZ h0 ht
  exact (horizon_screen_quotient_zero_iff (K t) (J t) (chartB G (c t).1 (N t))
    (hn t ht)).mp (congrArg Prod.fst hw)

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_covariant_jacobi_radical