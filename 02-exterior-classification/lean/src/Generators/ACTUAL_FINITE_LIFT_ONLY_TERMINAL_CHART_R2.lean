import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_PHYSICAL_TUBE_IMPOSSIBLE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_COFINAL_ORIGINAL_PATH_CHART_CLOCK
import TOD6_HORIZON_GENERATOR_ACTUAL_COFOCAL_INVERSE_CLOCK_BUDGET

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
local notation "Q" => (ℝ × (B × ℝ))

namespace ClassificationInput

/-- Discharge the cofinal-length input of the actual finite
lift from the physical tube's uniform inverse-differential bound.
The terminal chart is selected from the original timelike path. -/
theorem original_finite_lift_cofinal_budget_from_terminal_chart_only
    (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : Q → M) (rb rr : ℝ)
    (hDim : Module.finrank ℝ Q = Module.finrank ℝ SpaceTimeModel)
    {p q : H.outside} (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ}
    (f : ℝ → horizonGeneratorPositiveTube B rb rr) (ha : a ∈ Ioc (0:ℝ) 1)
    (hf : ContinuousOn f (Ico 0 a))
    (he : EqOn (Ψ ∘ Subtype.val ∘ f) P.c (Ico 0 a))
    (hTube : ∃ b' ∈ Ioo (0:ℝ) a, ∃ c > (0:ℝ),
      ∀ t ∈ Ioo b' a,
        ContDiffAt ℝ (1+1) ((extChartAt STModel (P.c a)) ∘ Ψ) (f t).val ∧
        ∀ v : Q, c*‖v‖ ≤ ‖fderiv ℝ ((extChartAt STModel (P.c a)) ∘ Ψ) (f t).val v‖) :
    ∃ L : Ico (0:ℝ) a → ℝ, ∃ L₀ A : ℝ, 0 ≤ A ∧
      (let l : Filter (Ico (0:ℝ) a) := comap Subtype.val (𝓝[Ico (0:ℝ) a] a)
       Tendsto L l (𝓝 L₀) ∧
       ∃ J ∈ l, ∀ s ∈ J, ∀ s' ∈ J, dist (f s.val).val (f s'.val).val ≤ A*|L s-L s'|) := by
  classical
  let j := P.c a
  let e := extChartAt STModel j
  let F := e ∘ P.c
  let ℓ := Subtype.val ∘ f
  obtain ⟨b₀,hb₀,τ,K,hK,hF₀,_,hW₀⟩ := P.cofinal_original_written_chart_clock ha
  obtain ⟨b₁,hb₁,c,hc,hGeo⟩ := hTube
  let b := max b₀ b₁
  have hb : b ∈ Ioo (0:ℝ) a :=
    ⟨hb₀.1.trans_le (le_max_left _ _),max_lt hb₀.2 hb₁.2⟩
  have hB₀ : Ioo b a ⊆ Ioo b₀ a := fun _ h => ⟨(le_max_left _ _).trans_lt h.1,h.2⟩
  have hB₁ : Ioo b a ⊆ Ioo b₁ a := fun _ h => ⟨(le_max_right _ _).trans_lt h.1,h.2⟩
  have hF : ContinuousOn F (Icc b a) := hF₀.mono (Icc_subset_Icc_left (le_max_left _ _))
  have hℓ : ContinuousOn ℓ (Ico 0 a) := continuous_subtype_val.comp_continuousOn hf
  have hSub : Ioo b a ⊆ Ico 0 a := fun _ ht => ⟨(hb.1.trans ht.1).le,ht.2⟩
  have data (t : ℝ) (ht : t ∈ Ioo b a) :
      ∃ v : Q, ∃ w : SpaceTimeModel, HasDerivAt ℓ v t ∧ HasDerivAt F w t ∧
        fderiv ℝ (e ∘ Ψ) (ℓ t) v = w ∧ c*‖v‖ ≤ ‖fderiv ℝ (e ∘ Ψ) (ℓ t) v‖ ∧ K*‖w‖ ≤ τ w := by
    obtain ⟨_,w,hw,hCone⟩ := hW₀ t (hB₀ ht)
    obtain ⟨hD,hB⟩ := hGeo t (hB₁ ht)
    have hI : Injective (fderiv ℝ (e ∘ Ψ) (ℓ t)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have hb : c*‖x‖ ≤ ‖fderiv ℝ (e ∘ Ψ) (ℓ t) x‖ := hB x
      rw [hx,norm_zero] at hb
      exact norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hb hc) (norm_nonneg x))
    have he' : EqOn ((e ∘ Ψ) ∘ ℓ) F (Ico 0 a) := fun _ hs => congrArg e (he hs)
    obtain ⟨v,hv,hRead⟩ := horizon_tube_written_interior_lift_derivative
      (e ∘ Ψ) ℓ F a t w hDim ⟨hb.1.trans ht.1,ht.2⟩ hD hI hℓ he' hw
    exact ⟨v,w,hv,hw,hRead,hB v,hCone⟩
  let U := Ioo b a
  choose v w hP using fun t : U => data t t.property
  let v' := fun t : ℝ => if h : t ∈ U then v ⟨t,h⟩ else 0
  let w' := fun t : ℝ => if h : t ∈ U then w ⟨t,h⟩ else 0
  have hD (t : ℝ) (ht : t ∈ U) :
      HasDerivAt ℓ (v' t) t ∧ HasDerivAt F (w' t) t ∧
        fderiv ℝ (e ∘ Ψ) (ℓ t) (v' t) = w' t ∧
        c*‖v' t‖ ≤ ‖fderiv ℝ (e ∘ Ψ) (ℓ t) (v' t)‖ ∧ K*‖w' t‖ ≤ τ (w' t) := by
    simpa only [v',w',dite_eq_left ht] using hP ⟨t,ht⟩
  let L := τ ∘ F
  have hL := horizon_original_cofinal_chart_inverse_clock_budget ℓ v' F w'
    (fun t => fderiv ℝ (e ∘ Ψ) (ℓ t)) τ hb.2 hc hK (hℓ.mono hSub) hF
    (fun t ht => ⟨(hD t ht).1,(hD t ht).2.1⟩)
    (fun t ht => (hD t ht).2.2.1) (fun t ht => (hD t ht).2.2.2.1)
    (fun t ht => (hD t ht).2.2.2.2)
  refine ⟨L ∘ Subtype.val,L a,K⁻¹/c,div_nonneg (inv_nonneg.mpr hK.le) hc.le,?_⟩
  let l : Filter (Ico (0:ℝ) a) := comap Subtype.val (𝓝[Ico (0:ℝ) a] a)
  have hU : U ∈ 𝓝[Ico (0:ℝ) a] a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb.2)] with t ht hbt
    exact ⟨hbt,ht.2⟩
  have hLe : 𝓝[Ico (0:ℝ) a] a ≤ 𝓝[U] a := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hU)
  refine ⟨(hL.1.mono_left hLe).comp tendsto_comap,Subtype.val ⁻¹' U,?_ ,?_⟩
  · exact Filter.preimage_mem_comap hU
  · intro s hs s' hs'
    exact hL.2 _ hs _ hs'

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_finite_lift_cofinal_budget_from_terminal_chart_only
