import TOD4_GRAPH_ACTUAL_OBSERVER_POSITIVE_METRIC_R3
import TOD4_GRAPH_ACTUAL_ANGLE_FIRST_GAIN

/-! From the genuine observer auxiliary positive form to the
written spacetime coordinates of the same unit normal and all
unit tangents. No derivative of an orthonormal frame is needed. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform Matrix
open scoped Matrix BigOperators
noncomputable section

theorem actualGraph_observer_coordinate_price
    (g : R4) (V u : V4) (i : Ix4) (C₀ C₁ : ℝ)
    (hg : IsUnit g.det) (hs : g.transpose=g) (hV : frameTwoEval g V V= -1)
    (orthPos : ∀ w : V4,frameTwoEval g V w=0→0≤frameTwoEval g w w)
    (h₀ : |(g⁻¹) i i|≤C₀) (h₁ : |V i|≤C₁) :
    (u i)^2≤(C₀+2*C₁^2)*(frameTwoEval g u u+2*(frameTwoEval g V u)^2) := by
  let G := actualGraphObserverPositive g V
  let L : R4 := g⁻¹+(2:ℝ) • rankTerm V V
  let E : V4 := frameUnit i
  let W := L *ᵥ E
  have hS : G.transpose=G := by
    ext a b
    simp only [G,Matrix.transpose_apply,actualGraphObserverPositive,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,rankTerm_slot]
    have hm := congrArg (fun Z : R4=>Z a b) hs
    change g b a=g a b at hm
    rw [hm]
    ring
  have hMul : G*L=1 := actualGraph_observerPositive_inverse_right g V hg hs hV
  have hW : G *ᵥ W=E := by
    change G *ᵥ (L *ᵥ E)=E
    rw [Matrix.mulVec_mulVec,hMul,Matrix.one_mulVec]
  have read (z : V4) : frameTwoEval G z W=z i := by
    unfold frameTwoEval
    rw [hW]
    classical
    simp [E,frameUnit,dotProduct,Pi.single_apply,mul_ite]
  have hWW : frameTwoEval G W W=(g⁻¹) i i+2*(V i)^2 := by
    rw [read]
    change (L *ᵥ E) i=_
    classical
    simp [L,E,frameUnit,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,rankTerm_slot,pow_two]
  have pos (z : V4) : 0≤frameTwoEval G z z :=
    actualGraph_observerPositive_preserves_nonnegative g V hs hV orthPos z
  have hb : 0≤C₁ := (abs_nonneg _).trans h₁
  have hb₂ : (V i)^2≤C₁^2 := by
    rw [←sq_abs (V i)]
    exact (sq_le_sq₀ (abs_nonneg _) hb).mpr h₁
  have hW' : frameTwoEval G W W≤C₀+2*C₁^2 := by
    rw [hWW]
    have h := (le_abs_self _).trans h₀
    nlinarith only [h,hb₂]
  have hh := actualGraph_finite_nonnegative_form_cauchy G hS pos u W
  rw [read] at hh
  have r := hh.trans (mul_le_mul_of_nonneg_left hW' (pos u))
  rw [actualGraph_observerPositive_square g V u hs] at r
  exact r.trans_eq (mul_comm _ _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observer_coordinate_price