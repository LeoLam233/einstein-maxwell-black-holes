import integration_tod3.RestActualNativeLapseCaccioppoliAlgebra
import integration_tod3.RestActualAtlasLapseEnergy

/-! The measure-theoretic absorption for actual compact collar
tests. The native geometry supplies the finite integrals and the
one true integration identity; no differentiation of a limiting
end trace is used. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_mass_inner_caccioppoli_absorb_signed_atlas_test
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (E P V Q W : Y→ℝ)
    (EI : Integrable E μ) (PI : Integrable P μ) (VI : Integrable V μ)
    (QI : Integrable Q μ) (WI : Integrable W μ)
    (stokes : (∫ x,E x+P x ∂μ)=0)
    (young : ∀ x : Y, |P x|≤E x/2+2*V x)
    (flux : ∀ x : Y, |Q x|≤E x/2+W x/2) :
    (∫ x,E x ∂μ)≤4*(∫ x,V x ∂μ) ∧
      |∫ x,Q x ∂μ|≤2*(∫ x,V x ∂μ)+(∫ x,W x ∂μ)/2 := by
  have H (x : Y) : (1/2:ℝ)*E x-2*V x≤E x+P x := by
    have K := (neg_le_abs (P x)).trans (young x)
    linarith only [K]
  have B := integral_mono ((EI.const_mul (1/2:ℝ)).sub (VI.const_mul 2)) (EI.add PI) H
  change (∫ x,(1/2:ℝ)*E x-2*V x ∂μ)≤(∫ x,E x+P x ∂μ) at B
  rw [stokes,integral_sub (EI.const_mul (1/2:ℝ)) (VI.const_mul 2),
    integral_const_mul,integral_const_mul] at B
  have A : (∫ x,E x ∂μ)≤4*(∫ x,V x ∂μ) := by linarith only [B]
  refine ⟨A,?_⟩
  have S (x : Y) : |Q x|≤(1/2:ℝ)*E x+(1/2:ℝ)*W x := by
    have P := flux x
    linarith only [P]
  have C := integral_mono QI.abs ((EI.const_mul (1/2:ℝ)).add (WI.const_mul (1/2:ℝ))) S
  change (∫ x,|Q x| ∂μ)≤(∫ x,(1/2:ℝ)*E x+(1/2:ℝ)*W x ∂μ) at C
  rw [integral_add (EI.const_mul (1/2:ℝ)) (WI.const_mul (1/2:ℝ)),
    integral_const_mul,integral_const_mul] at C
  have D : |∫ x,Q x ∂μ|≤∫ x,|Q x| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f:=Q) (μ:=μ))
  linarith only [D,C,A]

theorem rest_mass_inner_caccioppoli_zero_pairing_limit
    (A B P : ℕ→ℝ) (A0 : Tendsto A atTop (𝓝 0)) (B0 : Tendsto B atTop (𝓝 0))
    (H : ∀ n,|P n|≤2*A n+B n/2) :
    Tendsto P atTop (𝓝 0) := by
  have M : Tendsto (fun n=>2*A n+B n/2) atTop (𝓝 0) := by
    have K : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have L := (K.mul A0).add (B0.div_const 2)
    simpa only [mul_zero,zero_div,add_zero] using L
  have E : Tendsto (fun n=>|P n|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds M
      (fun n=>abs_nonneg _) H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using E

#print axioms rest_mass_inner_caccioppoli_absorb_signed_atlas_test
#print axioms rest_mass_inner_caccioppoli_zero_pairing_limit
end
end EMClassification.Tod3.RestHarmonic
