import integration_tod3.SpinNormalizationJet
import integration_tod3.SpinDiracCS
import Mathlib.Tactic.FieldSimp

/-! C30R L5035–5046. The cutoff of a genuine Dirac-null spinor
has the claimed pointwise energy bound, and the true weighted
Cauchy on the large annuli gives the T^{-1/2} budget. -/
namespace EMClassification.Tod3.SpinClifford

open EMClassification.Tod3.SpinRegularization
open MeasureTheory

noncomputable section

theorem actual_cutoff_dirac_jet (χ : ℝ) (dχ : Tangent) (ξ : Spin) (dξ : Fin 3→Spin) :
    diracJet (fun i => ((χ^2:ℝ):ℂ) • dξ i+((2*χ*dχ i:ℝ):ℂ) • ξ) =
      ((χ^2:ℝ):ℂ) • diracJet dξ+((2*χ:ℝ):ℂ) • clV dχ ξ := by
  unfold diracJet
  funext i
  fin_cases i <;> apply Complex.ext <;> spin_components

theorem cutoff_spin_point_price (χ τ : ℝ) (t : 0<τ) (dχ : Tangent) (ξ : Spin) :
    sqSpin (((2*χ:ℝ):ℂ) • clV dχ ξ)/(f (χ^4*sqSpin ξ) τ)^2 ≤
      4*dot dχ dχ*Real.sqrt (sqSpin ξ) := by
  let U := sqSpin ξ
  let D := dot dχ dχ
  have u : 0≤U := by
    dsimp [U,sqSpin,hRe]
    nlinarith only [sq_nonneg (ξ 0).re,sq_nonneg (ξ 0).im,sq_nonneg (ξ 1).re,sq_nonneg (ξ 1).im]
  have d : 0≤D := by
    dsimp [D,dot]
    nlinarith only [sq_nonneg (dχ 0),sq_nonneg (dχ 1),sq_nonneg (dχ 2)]
  have pt : 0<f (χ^4*U) τ := source_f_positive (mul_nonneg (show 0≤χ^4 by positivity) u) t
  have c : χ^2*Real.sqrt U≤(f (χ^4*U) τ)^2 := by
    rw [source_f_square]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt u]
    nlinarith only [sq_nonneg τ]
  have cc := mul_le_mul_of_nonneg_right c (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) d)
     (Real.sqrt_nonneg U))
  have e : sqSpin (((2*χ:ℝ):ℂ) • clV dχ ξ)=(2*χ)^2*(D*U) := by
    dsimp [D,U]
    spin_components
  rw [e]
  apply (div_le_iff₀ (sq_pos_of_pos pt)).2
  have ee := Real.sq_sqrt u
  nlinarith only [cc,congrArg (fun t : ℝ => 4*χ^2*D*t) ee]

end
end EMClassification.Tod3.SpinClifford

namespace EMClassification.Tod3.SpinEnd
open MeasureTheory

noncomputable section

theorem annular_weighted_cutoff_price {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ω u : X→ℝ} {T C : ℝ}
    (t : 0<T) (w : ∀ x,0<ω x) (wm : Measurable ω) (um : AEStronglyMeasurable u μ)
    (U : Integrable (fun x=>ω x*(u x)^2) μ)
    (W : Integrable (fun x=>(ω x)⁻¹) μ)
    (area : (∫ x,(ω x)⁻¹ ∂μ)≤C*T^3) :
    Integrable u μ ∧ ((∫ x,|u x| ∂μ)/T^2)^2≤(C/T)*(∫ x,ω x*(u x)^2 ∂μ) := by
  let a : X→ℝ := fun x=>Real.sqrt (ω x)*|u x|
  let b : X→ℝ := fun x=>(Real.sqrt (ω x))⁻¹
  have uabs : AEStronglyMeasurable (fun x => |u x|) μ := by simpa only [Real.norm_eq_abs] using um.norm
  have am : AEStronglyMeasurable a μ := ((Real.continuous_sqrt.measurable.comp wm).aestronglyMeasurable).mul uabs
  have bm : AEStronglyMeasurable b μ := ((Real.continuous_sqrt.measurable.comp wm).inv).aestronglyMeasurable
  have ai (x : X) : (a x)^2=ω x*(u x)^2 := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (w x).le,sq_abs]
  have bi (x : X) : (b x)^2=(ω x)⁻¹ := by
    dsimp [b]
    rw [inv_pow,Real.sq_sqrt (w x).le]
  have p₀ : (fun x=>a x*b x)=(fun x=>|u x|) := by
    funext x
    dsimp [a,b]
    have p := Real.sqrt_pos.2 (w x)
    field_simp [p.ne']
  obtain ⟨i,h⟩ := weighted_cauchy_schwarz am bm
    (by simpa only [ai] using U) (by simpa only [bi] using W)
  rw [p₀] at i h
  have Iu : Integrable u μ := by
    apply i.mono' um
    exact Filter.Eventually.of_forall fun x=>by simp [Real.norm_eq_abs]
  refine ⟨Iu,?_⟩
  have m : 0≤∫ x,ω x*(u x)^2 ∂μ:=integral_nonneg fun x=>mul_nonneg (w x).le (sq_nonneg _)
  simp only [ai,bi] at h
  have q := h.trans (mul_le_mul_of_nonneg_left area m)
  have E : ((∫ x,|u x| ∂μ)/T^2)^2=((∫ x,|u x| ∂μ)^2)/(T^4) := by
    rw [div_pow]
    ring
  rw [E]
  apply (div_le_iff₀ (pow_pos t 4)).mpr
  have eq : (C/T)*(∫ x,ω x*(u x)^2 ∂μ)*T^4=(∫ x,ω x*(u x)^2 ∂μ)*(C*T^3) := by
    field_simp [t.ne']
  exact eq.symm ▸ q

#print axioms EMClassification.Tod3.SpinClifford.actual_cutoff_dirac_jet
#print axioms EMClassification.Tod3.SpinClifford.cutoff_spin_point_price
#print axioms annular_weighted_cutoff_price

end
end EMClassification.Tod3.SpinEnd
