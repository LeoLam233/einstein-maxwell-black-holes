import TOD4_GRAPH_ACTUAL_OUTER_SIGNED_TRUNCATION_TRUE_GRADIENT_R3
import TOD4_GRAPH_ACTUAL_OUTER_LOG_SHIFT_L2_SAME_CARTESIAN_R2

/-! Testing the actual maximal graph on one exterior copy with its
signed height truncation gives the uniform original L² slope price.
The static remainder cannot supply a negative boundary payment. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

private theorem actualS1_outer_energy_pointwise_Young
    (c a b q r : ℝ) (c0 : 0<c) (Q : c*b^2≤q-r) (R : -r≤a*b) :
    c^2*b^2≤2*c*q+a^2 := by
  have H := mul_le_mul_of_nonneg_left Q (show 0≤2*c by positivity)
  have J := mul_le_mul_of_nonneg_left R (show 0≤2*c by positivity)
  have K := sq_nonneg (a-c*b)
  nlinarith only [H,J,K]

theorem actualOuterGraph_maximal_same_signed_truncation_uniform_energy
    (U static : Set SpaceModel) (Um : MeasurableSet U) (Sm : MeasurableSet static)
    (u : SpaceModel→ℝ) (B : ℝ) (B0 : 0<B)
    (A : SpaceModel→(SpaceModel→L[ℝ] ℝ)→(SpaceModel→L[ℝ] ℝ)→ℝ) (c : ℝ) (c0 : 0<c)
    (w : SpaceModel→ℝ) (same : w = actualOuterSignedHeightTruncation B u)
    (uD : ∀ x∈U,DifferentiableAt ℝ u x)
    (Gw G0 : SpaceModel→ℝ) (Gw0 : ∀ x,Gw x=‖fderiv ℝ w x‖)
    (price : ∀ x∈U, -A x 0 (fderiv ℝ w x)≤G0 x*Gw x)
    (secant : ∀ x∈U,B < |u x|→
      c*‖fderiv ℝ u x‖^2≤A x (fderiv ℝ u x) (fderiv ℝ u x)-A x 0 (fderiv ℝ u x))
    (pair : SpaceModel→ℝ)
    (read : ∀ x∈U,pair x = if B < |u x| then A x (fderiv ℝ u x) (fderiv ℝ w x) else 0)
    (off : ∀ x∈static,0≤pair x)
    (Ip : IntegrableOn pair U volume)
    (Ig : IntegrableOn (fun x=>Gw x^2) U volume)
    (I0 : IntegrableOn (fun x=>G0 x^2) U volume)
    (weak : (∫ x in U,pair x)+(∫ x in static,pair x)=0) :
    (∫ x in U,Gw x^2) ≤ (∫ x in U,G0 x^2)/(c^2) := by
  have point (x : SpaceModel) (X : x∈U) :
      c^2*Gw x^2≤2*c*pair x+G0 x^2 := by
    have W : fderiv ℝ w x = if B < |u x| then fderiv ℝ u x else 0 := by
      rw [same,actualOuterGraph_same_signed_truncation_gradient B B0 u x (uD x X)]
    by_cases P : B < |u x|
    · have Q := secant x X P
      have R := price x X
      rw [ite_eq_left P] at W
      rw [Gw0,W] at R
      rw [read x X,ite_eq_left P,Gw0,W]
      exact actualS1_outer_energy_pointwise_Young c (G0 x) (‖fderiv ℝ u x‖)
        (A x (fderiv ℝ u x) (fderiv ℝ u x)) (A x 0 (fderiv ℝ u x)) c0 Q R
    · rw [ite_eq_right P] at W
      rw [read x X,ite_eq_right P,Gw0,W]
      simp only [norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add]
      exact sq_nonneg _
  have A' : ∀ᵐ x ∂((volume : Measure SpaceModel).restrict U),
      c^2*Gw x^2≤2*c*pair x+G0 x^2 := by
    exact (ae_restrict_iff' Um).mpr (Eventually.of_forall point)
  have off' : 0≤∫ x in static,pair x := by
    exact integral_nonneg_of_ae ((ae_restrict_iff' Sm).mpr (Eventually.of_forall off))
  have Q := integral_mono_ae (Ig.const_mul (c^2)) ((Ip.const_mul (2*c)).add I0) A'
  change (∫ x in U,c^2*Gw x^2)≤∫ x in U,2*c*pair x+G0 x^2 at Q
  rw [integral_const_mul,integral_add (Ip.const_mul (2*c)) I0,integral_const_mul] at Q
  have T : (∫ x in U,pair x)≤0 := by linarith only [weak,off']
  have Z := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*c by positivity) T
  apply (le_div_iff₀ (sq_pos_of_pos c0)).mpr
  rw [mul_comm]
  linarith only [Q,Z]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterGraph_maximal_same_signed_truncation_uniform_energy
