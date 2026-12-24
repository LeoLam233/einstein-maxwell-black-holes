import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! C30R L5446–5464, actual off-axis complex Kerr--Newman data.
These identities use no Einstein equation and supply the converse
starting point to the stationary residual transport. -/
namespace EMClassification.KNConverse
open Complex
noncomputable section
set_option autoImplicit false

def knNormalizedComplexInv (r a x:ℝ) : ℂ :=
  ((r:ℂ)+Complex.I*a*x)⁻¹

def knNormalizedDensity (r a x:ℝ) : ℝ :=
  (r^2+a^2*x^2)⁻¹

theorem kn_offshell_original_inverse_and_density (r a x:ℝ) (r0:0<r) :
    let U := knNormalizedComplexInv r a x
    let D := knNormalizedDensity r a x
    U.re=r*D ∧ U.im= -a*x*D ∧ Complex.normSq U=D ∧
      star U*U^2=(D:ℂ)*U := by
  let z : ℂ := (r:ℂ)+Complex.I*a*x
  have zr : z.re=r := by simp [z,Complex.mul_re]
  have zi : z.im=a*x := by simp [z,Complex.mul_im]
  have D0 : 0<r^2+a^2*x^2 := by positivity
  have ns : Complex.normSq z=r^2+a^2*x^2 := by
    rw [Complex.normSq_apply,zr,zi]
    ring
  have Uread : knNormalizedComplexInv r a x=z⁻¹ := rfl
  simp only [Uread]
  unfold knNormalizedDensity
  have real : z⁻¹.re=r*(r^2+a^2*x^2)⁻¹ := by
    rw [Complex.inv_re,zr,ns,div_eq_mul_inv]
  have imag : z⁻¹.im= -a*x*(r^2+a^2*x^2)⁻¹ := by
    rw [Complex.inv_im,zi,ns,div_eq_mul_inv]
    ring
  have n : Complex.normSq z⁻¹=(r^2+a^2*x^2)⁻¹ := by rw [Complex.normSq_inv,ns]
  refine ⟨real,imag,n,?_⟩
  rw [←n,pow_two]
  calc
    star (z⁻¹)*(z⁻¹*z⁻¹) = (z⁻¹*star (z⁻¹))*z⁻¹ := by ring
    _=(Complex.normSq z⁻¹:ℂ)*z⁻¹ := by
      have L : z⁻¹*star (z⁻¹)=((Complex.normSq z⁻¹:ℝ):ℂ) := Complex.mul_conj z⁻¹
      rw [L]

theorem kn_offshell_original_complex_potential_identity (r a x:ℝ) (r0:0<r) :
    let U := knNormalizedComplexInv r a x
    (2:ℂ)*a*x*U+Complex.I=Complex.I*((r^2+a^2*x^2:ℝ):ℂ)*U^2 := by
  let z : ℂ := (r:ℂ)+Complex.I*a*x
  have hz : z≠0 := by
    intro eq
    have e := congrArg Complex.re eq
    simp [z,Complex.mul_re] at e
    exact r0.ne' e
  change (2:ℂ)*a*x*z⁻¹+Complex.I=Complex.I*((r^2+a^2*x^2:ℝ):ℂ)*(z⁻¹)^2
  field_simp [hz]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  unfold z
  ring_nf
  rw [show Complex.I^3 = -Complex.I by rw [show (3:ℕ)=2+1 by decide,pow_succ,Complex.I_sq];ring]
  rw [Complex.I_sq]
  ring

theorem kn_offshell_original_norm_from_ernst_data (r a x β:ℝ) (r0:0<r) :
    let U := knNormalizedComplexInv r a x
    let E := 1-2*U
    let Φ := (β:ℂ)*U
    E.re+Complex.normSq Φ=1-(2*r-β^2)*knNormalizedDensity r a x := by
  dsimp only
  obtain ⟨hR,_,hN,_⟩ := kn_offshell_original_inverse_and_density r a x r0
  have R : (2:ℂ).re=2 := by norm_num
  have I : (2:ℂ).im=0 := by norm_num
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,R,I,
    Complex.normSq_mul,Complex.normSq_ofReal,hN,hR]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_offshell_original_inverse_and_density
#print axioms EMClassification.KNConverse.kn_offshell_original_complex_potential_identity
#print axioms EMClassification.KNConverse.kn_offshell_original_norm_from_ernst_data
