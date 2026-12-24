import NORMALIZATION_TRANSVERSE_ABSORPTION
import TOD2_NORM_RADIAL_FINAL_POSITIVE_R2

/-! Actual logical final meter for C30R §2, L496–597.
One common P² is the same weighted f integral in the Stokes
upper budget and the positive radial lower bound. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3830
set_option maxHeartbeats 1750000

theorem norm_same_transverse_absorbed_Stokes
    (T C ε m a U G P : ℝ) (c : 1≤C) (e : 0≤ε) (small : 10*C^2*ε≤1)
    (m0 : 0≤m) (a0 : 0≤a) (u0 : 0≤U) (g0 : 0≤G) (p0 : 0≤P)
    (A : a≤C*(m+P)) (B : U≤C*ε*(a+P))
    (D : m≤C*(P+ε*U+ε^2*(m+a+P))) (H : G≤C*P)
    (Stokes : |T|≤C*(U^2+2*a^2+m^2+G^2+2*P^2)) :
    |T|≤C*(4*(12*C^2)^2+C^2+2)*P^2 := by
  have h := killingTail_transverse_absorption C ε m a U P c e small m0 a0 u0 p0 A B D
  let L := 12*C^2*P
  have mL : m≤L := by dsimp only [L];linarith only [h,a0,u0]
  have aL : a≤L := by dsimp only [L];linarith only [h,m0,u0]
  have uL : U≤L := by dsimp only [L];linarith only [h,m0,a0]
  have M₂ := pow_le_pow_left₀ m0 mL 2
  have A₂ := pow_le_pow_left₀ a0 aL 2
  have U₂ := pow_le_pow_left₀ u0 uL 2
  have G₂ := pow_le_pow_left₀ g0 H 2
  have Q : U^2+2*a^2+m^2+G^2+2*P^2≤4*L^2+(C*P)^2+2*P^2 := by
    linarith only [M₂,A₂,U₂,G₂]
  exact (Stokes.trans (mul_le_mul_of_nonneg_left Q (zero_le_one.trans c))).trans_eq
    (by unfold L;ring)

theorem norm_same_transverse_positive_stokes_excludes
    (f g : ℝ→NormPlane→ℝ) (m a U G P : ℝ→ℝ)
    (Z₀ δ K C : ℝ) (d : 0<δ) (c : 1≤C)
    (family : ∀Z:ℝ,Z₀≤Z→0<Z→
      let ε := Z^(-δ/2:ℝ)
      Continuous (f Z) ∧ Continuous (g Z) ∧ (∀x,0<f Z x) ∧
      Integrable (fun x=>f Z x*normTransverseWeight Z δ x) ∧
      (∀x,|g Z x-δ*Z^δ*normTransverseWeight Z δ x|≤K*normTransverseWeight Z δ x) ∧
      0≤m Z ∧ 0≤a Z ∧ 0≤U Z ∧ 0≤G Z ∧ 0≤P Z ∧
      (P Z)^2=(∫x,f Z x*normTransverseWeight Z δ x) ∧
      a Z≤C*(m Z+P Z) ∧ U Z≤C*ε*(a Z+P Z) ∧
      m Z≤C*(P Z+ε*U Z+ε^2*(m Z+a Z+P Z)) ∧ G Z≤C*P Z ∧
      |∫x,f Z x*g Z x|≤C*((U Z)^2+2*(a Z)^2+(m Z)^2+(G Z)^2+2*(P Z)^2)) :
    False := by
  have q : Tendsto (fun Z:ℝ=>10*C^2*Z^(-δ/2:ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun Z:ℝ=>Z^(-(δ/2):ℝ)) atTop (𝓝 0) :=
      _root_.tendsto_rpow_neg_atTop (half_pos d)
    have eq : -δ/2=(- (δ/2)) := by ring
    simpa only [eq,mul_zero] using h.const_mul (10*C^2)
  obtain ⟨B,b⟩ := eventually_atTop.mp (q.eventually (Iio_mem_nhds zero_lt_one))
  apply norm_original_uniform_radial_lower_rules_out_null f g (max Z₀ B) δ K
    (C*(4*(12*C^2)^2+C^2+2)) d
  intro Z hZ z
  obtain ⟨A,B₀,P0,In,G0,m0,a0,u0,g0,p0,exactP,hA,hU,hD,hG,S⟩ :=
    family Z ((le_max_left _ _).trans hZ) z
  refine ⟨A,B₀,P0,In,G0,?_⟩
  have sm : 10*C^2*Z^(-δ/2:ℝ)≤1 := (b Z ((le_max_right _ _).trans hZ)).le
  have X := norm_same_transverse_absorbed_Stokes (∫x,f Z x*g Z x) C (Z^(-δ/2:ℝ))
    (m Z) (a Z) (U Z) (G Z) (P Z) c (Real.rpow_nonneg z.le _) sm m0 a0 u0 g0 p0
    hA hU hD hG S
  rw [exactP] at X
  exact X

end
end EMClassification
#print axioms EMClassification.norm_same_transverse_absorbed_Stokes
#print axioms EMClassification.norm_same_transverse_positive_stokes_excludes

