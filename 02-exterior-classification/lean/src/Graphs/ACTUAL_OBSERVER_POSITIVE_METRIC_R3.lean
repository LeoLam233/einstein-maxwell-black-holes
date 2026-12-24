import TOD4_HORIZONTAL_SHARP_ACTUAL_CONGRUENCE_R3

/-! Use the real positive observer metric g+2V♭⊗V♭ at the
same point. Its inverse is g⁻¹+2V⊗V and directly controls all
written coordinates, so angle constants do not depend on arbitrary
choices of moving Lorentz frames. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform Matrix
open scoped Matrix BigOperators
noncomputable section

def actualGraphObserverPositive (g : R4) (V : V4) : R4 :=
  g+(2:ℝ) • rankTerm (g *ᵥ V) (g *ᵥ V)

theorem actualGraph_observerPositive_inverse_right (g : R4) (V : V4)
    (hg : IsUnit g.det) (hs : g.transpose=g) (hV : frameTwoEval g V V= -1) :
    actualGraphObserverPositive g V*(g⁻¹+(2:ℝ) • rankTerm V V)=1 := by
  let ξ := g *ᵥ V
  have hInv : g⁻¹ *ᵥ ξ=V := by
    change g⁻¹ *ᵥ (g *ᵥ V)=V
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul g hg,Matrix.one_mulVec]
  have hξ : ξ ᵥ* g⁻¹=V := by rw [←Matrix.mulVec_transpose,Matrix.transpose_nonsing_inv,hs,hInv]
  have hDot : (∑ k : Ix4,ξ k*V k)= -1 := by
    rw [←hV]
    unfold frameTwoEval dotProduct
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  change (g+(2:ℝ) • rankTerm ξ ξ)*(g⁻¹+(2:ℝ) • rankTerm V V)=1
  rw [add_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_nonsing_inv g hg,matrix_mul_rankTerm,rankTerm_mul_matrix,hξ]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,rankTerm_slot]
  rw [rankTerm_comp,hDot]
  ring

theorem actualGraph_observerPositive_inverse (g : R4) (V : V4)
    (hg : IsUnit g.det) (hs : g.transpose=g) (hV : frameTwoEval g V V= -1) :
    (actualGraphObserverPositive g V)⁻¹=g⁻¹+(2:ℝ) • rankTerm V V :=
  Matrix.inv_eq_right_inv (actualGraph_observerPositive_inverse_right g V hg hs hV)

theorem actualGraph_observerPositive_square (g : R4) (V u : V4) (hs : g.transpose=g) :
    frameTwoEval (actualGraphObserverPositive g V) u u=
      frameTwoEval g u u+2*(frameTwoEval g V u)^2 := by
  unfold actualGraphObserverPositive frameTwoEval
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,rankTerm_covector_pair]
  rw [show u ⬝ᵥ (g *ᵥ V)=V ⬝ᵥ (g *ᵥ u) from horizontalSharp_frame_symmetry g hs u V]
  rfl

theorem actualGraph_observerPositive_preserves_nonnegative
    (g : R4) (V : V4) (hs : g.transpose=g) (hV : frameTwoEval g V V= -1)
    (orthPos : ∀ w : V4, frameTwoEval g V w=0→0≤frameTwoEval g w w) (u : V4) :
    0≤frameTwoEval (actualGraphObserverPositive g V) u u := by
  let s := frameTwoEval g V u
  let W := u+s • V
  have hO : frameTwoEval g V W=0 := by
    rw [show W=u+s • V from rfl,frameTwoEval_add_right,frameTwoEval_smul_right,hV]
    change s+s*(-1)=0
    ring
  have hW : frameTwoEval g W W=frameTwoEval g u u+s^2 := by
    rw [show W=u+s • V from rfl,frameTwoEval_add_left,frameTwoEval_add_right,
      frameTwoEval_add_right,frameTwoEval_smul_left,frameTwoEval_smul_left,
      frameTwoEval_smul_right,frameTwoEval_smul_right,horizontalSharp_frame_symmetry g hs u V,hV]
    change frameTwoEval g u u + s*s +(s*s+s*(s*(-1)))=_
    ring
  have b := orthPos W hO
  rw [hW] at b
  rw [actualGraph_observerPositive_square g V u hs]
  change 0≤frameTwoEval g u u+2*s^2
  linarith only [b,sq_nonneg s]

theorem actualGraph_finite_nonnegative_form_cauchy
    (g : R4) (hs : g.transpose=g) (h0 : ∀ u : V4,0≤frameTwoEval g u u)
    (u v : V4) :
    (frameTwoEval g u v)^2≤(frameTwoEval g u u)*(frameTwoEval g v v) := by
  let a := frameTwoEval g u u
  let b := frameTwoEval g u v
  let c := frameTwoEval g v v
  have ha : 0≤a := h0 u
  have hc : 0≤c := h0 v
  have P (q : ℝ) : 0≤a+2*b*q+c*q^2 := by
    have H := h0 (u+q • v)
    rw [frameTwoEval_add_left,frameTwoEval_add_right,frameTwoEval_add_right,
      frameTwoEval_smul_left,frameTwoEval_smul_left,frameTwoEval_smul_right,frameTwoEval_smul_right,
      ←horizontalSharp_frame_symmetry g hs u v] at H
    change 0≤a+q*b+(q*b+q*(q*c)) at H
    linarith only [H]
  by_cases hz : c=0
  · by_cases hb : b=0
    · change b^2≤a*c
      rw [hb,hz,mul_zero,zero_pow (by decide : 2≠0)]
    · have h := P (-(a+1)/(2*b))
      rw [hz,zero_mul,add_zero] at h
      have hE : a+2*b*(-(a+1)/(2*b))= -1 := by field_simp; ring
      rw [hE] at h
      linarith only [h]
  · have hp : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    have h := P (-b/c)
    have id : (a+2*b*(-b/c)+c*(-b/c)^2)*c=a*c-b^2 := by field_simp; ring
    have z := mul_nonneg h hp.le
    rw [id] at z
    exact sub_nonneg.mp z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observerPositive_inverse
#print axioms EMClassification.Tod4.actualGraph_observerPositive_preserves_nonnegative
#print axioms EMClassification.Tod4.actualGraph_finite_nonnegative_form_cauchy
