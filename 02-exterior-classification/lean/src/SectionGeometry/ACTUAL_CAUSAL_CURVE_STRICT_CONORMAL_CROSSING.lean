import TOD4_S1_ACTUAL_HALFSPACE_INWARD_MOLLIFIER_CONORMAL_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! For a Lipschitz physical causal curve parameterized by auxiliary
length, the same smooth graph defining function grows at the
strict conormal margin. The proof uses the actual a.e. derivative
and FTC, so it also covers original nonsmooth causal segments. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualS1_strict_ae_conormal_price_integrates_on_the_same_curve
    (a b m : ℝ) (w : ℝ→ℝ) {L : NNReal}
    (Lip : LipschitzOnWith L w (Ioo a b))
    (margin : ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a b→m≤deriv w t)
    (s t : ℝ) (S : s∈Ioo a b) (T : t∈Ioo a b) (ST : s≤t) :
    m*(t-s)≤w t-w s := by
  have sub : uIcc s t⊆Ioo a b := by
    rw [uIcc_of_le ST]
    intro z Z
    exact ⟨S.1.trans_le Z.1,Z.2.trans_lt T.2⟩
  have A : AbsolutelyContinuousOnInterval w s t := (Lip.mono sub).absolutelyContinuousOnInterval
  have M : (fun _ : ℝ=>m)≤ᵐ[(volume : Measure ℝ).restrict (Icc s t)] deriv w := by
    filter_upwards [ae_restrict_of_ae margin,ae_restrict_mem measurableSet_Icc] with z Z H
    exact Z (sub (by rwa [uIcc_of_le ST]))
  have B := intervalIntegral.integral_mono_ae_restrict ST
    (intervalIntegrable_const (c:=m)) A.intervalIntegrable_deriv M
  rw [A.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at B
  exact B

theorem actualS1_actual_Lipschitz_future_curve_crosses_strict_graph_with_two_signs
    (a b m : ℝ) (m0 : 0<m) (γ : ℝ→SpaceTimeModel)
    (d : SpaceTimeModel→ℝ) (t : ℝ) (T : t∈Ioo a b) (zero : d (γ t)=0)
    {L : NNReal} (Lip : LipschitzOnWith L (d∘γ) (Ioo a b))
    (Dd : ∀ s∈Ioo a b,DifferentiableAt ℝ d (γ s))
    (cone : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a b→
      DifferentiableAt ℝ γ s ∧ m≤fderiv ℝ d (γ s) (deriv γ s)) :
    (∀ᶠ s in 𝓝[<] t,d (γ s)<0) ∧ (∀ᶠ s in 𝓝[>] t,0<d (γ s)) := by
  have H : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a b→m≤deriv (d∘γ) s := by
    filter_upwards [cone] with s C S
    obtain ⟨D,P⟩ := C S
    exact ((Dd s S).hasFDerivAt.comp_hasDerivAt s D.hasDerivAt).deriv.symm ▸ P
  have nearL : ∀ᶠ s in 𝓝[<] t,s∈Ioo a b :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a b from Ioo_mem_nhds T.1 T.2).filter_mono nhdsWithin_le_nhds
  have nearR : ∀ᶠ s in 𝓝[>] t,s∈Ioo a b :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a b from Ioo_mem_nhds T.1 T.2).filter_mono nhdsWithin_le_nhds
  refine ⟨?_,?_⟩
  · have left : ∀ᶠ s in 𝓝[<] t,s<t := self_mem_nhdsWithin
    filter_upwards [nearL,left] with s S L'
    have E := actualS1_strict_ae_conormal_price_integrates_on_the_same_curve a b m
      (d∘γ) Lip H s t S T L'.le
    have P := mul_pos m0 (sub_pos.mpr L')
    change m*(t-s)≤d (γ t)-d (γ s) at E
    rw [zero] at E
    linarith
  · have right : ∀ᶠ s in 𝓝[>] t,t<s := self_mem_nhdsWithin
    filter_upwards [nearR,right] with s S R'
    have E := actualS1_strict_ae_conormal_price_integrates_on_the_same_curve a b m
      (d∘γ) Lip H t s T S R'.le
    have P := mul_pos m0 (sub_pos.mpr R')
    change m*(s-t)≤d (γ s)-d (γ t) at E
    rw [zero] at E
    linarith

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_strict_ae_conormal_price_integrates_on_the_same_curve
#print axioms EMClassification.Tod4.actualS1_actual_Lipschitz_future_curve_crosses_strict_graph_with_two_signs
