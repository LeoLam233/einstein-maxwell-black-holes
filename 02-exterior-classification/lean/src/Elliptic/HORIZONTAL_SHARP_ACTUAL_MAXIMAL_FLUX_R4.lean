import TOD4_HORIZONTAL_SHARP_INVERSE_R3
import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! C30R (lapse-scaling). The physical three-dimensional volume
and the true rank-one shift yield a constant multiple in the
maximal graph flux: the space-dependent L cancels before any
derivative is taken. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryTransform
open scoped Topology BigOperators Matrix
noncomputable section

theorem horizontalSharp_base_stationary_covector (g : R4) (T : V4) (ell : ℝ)
    (hQ : sharpQ ell (sharpNorm g T)≠0) :
    horizontalSharpBase g T ell *ᵥ T =
      ((sharpQ ell (sharpNorm g T))^2)⁻¹ • (g *ᵥ T) := by
  let f := sharpNorm g T
  let q := sharpQ ell f
  let c := sharpC ell f
  let ξ := g *ᵥ T
  have hD : (∑ k : Ix4,ξ k*T k)= -f := by
    unfold f sharpNorm dotProduct
    rw [neg_neg]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR : rankTerm ξ ξ *ᵥ T=(-f) • ξ := by
    funext i
    simp only [Matrix.mulVec,dotProduct,rankTerm_slot,Pi.smul_apply,smul_eq_mul]
    change (∑ j : Ix4, ξ i*ξ j*T j)= -f*ξ i
    rw [mul_comm (-f),←hD,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (g-(c/q^2) • rankTerm ξ ξ)*ᵥ T=(q^2)⁻¹ • ξ
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hR,smul_smul]
  change ξ-(c/q^2*(-f)) • ξ=_
  have hS : ξ-(c/q^2*(-f)) • ξ=(1-c/q^2*(-f)) • ξ := by rw [sub_smul,one_smul]
  rw [hS]
  congr 1
  have hI := sharpQc_identity ell f
  change q^2+f*c=1 at hI
  have hq : q≠0 := hQ
  rw [←one_div]
  apply (eq_div_iff (pow_ne_zero 2 hq)).mpr
  field_simp [hq]
  linear_combination hI

theorem horizontalSharp_actual_volume_density
    (h : Matrix Ix3 Ix3 ℝ) (L : ℝ) (hL : 0<L) (_hdet : 0≤h.det) :
    Real.sqrt (((L^(-(2/3):ℝ)) • h).det)=L⁻¹*Real.sqrt h.det := by
  rw [Matrix.det_smul,Fintype.card_fin]
  have hp : (L^(-(2/3):ℝ))^3=(L⁻¹)^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL.le]
    norm_num only [Nat.cast_ofNat]
    rw [Real.rpow_neg hL.le]
    norm_num [inv_pow]
  rw [hp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hL.le)]

theorem horizontalSharp_same_maximal_flux
    (a : ℝ) (L ρ : SpaceModel→ℝ) (X : SpaceModel→Ix3→ℝ)
    (q : SpaceModel) (ha : a≠0) (hL : ∀ᶠ x in 𝓝 q,L x≠0) (hρ : ρ q≠0)
    (hD : ∀ i,DifferentiableAt ℝ (fun x=>ρ x*X x i) q) :
    horizontalDensitizedDivergence (fun x=>(L x)⁻¹*ρ x)
      (fun x i=>(L x/a)*X x i) q =
      L q/a*horizontalDensitizedDivergence ρ X q := by
  have hEq (i : Ix3) : (fun x=>(L x)⁻¹*ρ x*((L x/a)*X x i)) =ᶠ[𝓝 q]
      fun x=>a⁻¹*(ρ x*X x i) := hL.mono (fun x hx=>by field_simp)
  have hDer (i : Ix3) :
      fderiv ℝ (fun x=>(L x)⁻¹*ρ x*((L x/a)*X x i)) q (horizontalSpatialAxis i) =
        a⁻¹*fderiv ℝ (fun x=>ρ x*X x i) q (horizontalSpatialAxis i) := by
    rw [(hEq i).fderiv_eq,((hD i).hasFDerivAt.const_mul a⁻¹).fderiv,smul_apply,smul_eq_mul]
  unfold horizontalDensitizedDivergence
  simp_rw [hDer,←Finset.mul_sum]
  field_simp [hL.self_of_nhds]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalSharp_base_stationary_covector
#print axioms EMClassification.Tod4.horizontalSharp_actual_volume_density
#print axioms EMClassification.Tod4.horizontalSharp_same_maximal_flux