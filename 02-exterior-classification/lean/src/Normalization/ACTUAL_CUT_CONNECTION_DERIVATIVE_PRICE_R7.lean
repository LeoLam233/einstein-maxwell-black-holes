import TOD2_NORM_ADAPTED_CONNECTION_COEFFICIENTS_R2
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME

/-! Derivative of the actual adapted frame coefficient
matrix: the four blocks are 0, h⁻¹K, K, and Γ(h).
No derivative of an orthonormal frame is needed. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4140
set_option maxHeartbeats 1600000
local notation "E" => SpaceModel

theorem norm_original_CutConnection_ordinary_derivative_price
    (h K : SpatialCov2) (x : E) (i j : Ix3)
    (HK : ∀a b,DifferentiableAt ℝ (fun y=>K y a b) x)
    (HI : ∀a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x)
    (HΓ : ∀a b,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis a) b) x)
    (B D A U V : ℝ) (hB : 0≤B) (hD : 0≤D) (hA : 0≤A) (hU : 0≤U) (hV : 0≤V)
    (k : ∀a b,|K x a b|≤B) (dk : ∀a b,|fderiv ℝ (fun y=>K y a b) x (endUnitAxis j)|≤D)
    (inv : ∀a b,|((h x)⁻¹) a b|≤A)
    (dinv : ∀a b,|fderiv ℝ (fun y=>((h y)⁻¹) a b) x (endUnitAxis j)|≤U)
    (dΓ : ∀a b,|fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis a) b)
      x (endUnitAxis j)|≤V) (a b : Ix4) :
    DifferentiableAt ℝ (fun y=>normOriginalCutConnCoeff h K y i a b) x ∧
      |fderiv ℝ (fun y=>normOriginalCutConnCoeff h K y i a b) x (endUnitAxis j)|≤3*(U*B+A*D)+D+V := by
  have q0 : 0≤3*(U*B+A*D) := by positivity
  have t0 : 0≤3*(U*B+A*D)+D+V := by positivity
  induction a using Fin.cases <;> induction b using Fin.cases
  · change DifferentiableAt ℝ (fun _:E=>(0:ℝ)) x ∧
      |fderiv ℝ (fun _:E=>(0:ℝ)) x (endUnitAxis j)|≤_
    refine ⟨differentiableAt_const _,?_⟩
    change |fderiv ℝ (Function.const E (0:ℝ)) x (endUnitAxis j)|≤_
    rw [fderiv_const]
    change |(0:ℝ)|≤_
    simpa only [abs_zero] using t0
  · rename_i b
    let P := fun l:Ix3=>fun y:E=>((h y)⁻¹) b l*K y i l
    have eq : (fun y=>normOriginalCutConnCoeff h K y i 0 b.succ)=(fun y=>∑l,P l y) := by
      funext y
      change normCutShapeOperator h K y (endUnitAxis i) b=_
      change (∑l:Ix3,((h y)⁻¹) b l*endMatrixPair (K y) (endUnitAxis i) (endUnitAxis l))=∑l:Ix3,P l y
      exact Finset.sum_congr rfl (fun l _=>congrArg (((h y)⁻¹) b l*·)
        (norm_original_endMatrixPair_ordinary_axes (K y) i l))
    have reg (l:Ix3) (_ : l∈Finset.univ) : DifferentiableAt ℝ (P l) x := (HI b l).mul (HK i l)
    have der (l:Ix3) : |fderiv ℝ (P l) x (endUnitAxis j)|≤U*B+A*D := by
      have law := congrArg (fun Q:E→L[ℝ]ℝ=>Q (endUnitAxis j)) (fderiv_fun_mul (HI b l) (HK i l))
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at law
      change |fderiv ℝ (fun y=>((h y)⁻¹) b l*K y i l) x (endUnitAxis j)|≤_
      rw [law]
      refine (abs_add_le _ _).trans ?_
      have H₁ : |((h x)⁻¹) b l*fderiv ℝ (fun y=>K y i l) x (endUnitAxis j)|≤A*D := by
        rw [abs_mul];exact mul_le_mul (inv b l) (dk i l) (abs_nonneg _) hA
      have H₂ : |K x i l*fderiv ℝ (fun y=>((h y)⁻¹) b l) x (endUnitAxis j)|≤B*U := by
        rw [abs_mul];exact mul_le_mul (k i l) (dinv b l) (abs_nonneg _) hB
      linarith only [H₁,H₂]
    rw [eq]
    refine ⟨DifferentiableAt.fun_sum reg,?_⟩
    have z := congrArg (fun Q:E→L[ℝ]ℝ=>Q (endUnitAxis j)) (fderiv_fun_sum reg)
    simp only [_root_.sum_apply] at z
    rw [z]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤∑_l:Ix3,(U*B+A*D) := Finset.sum_le_sum (fun l _=>der l)
      _ = 3*(U*B+A*D) := by simp;ring
      _ ≤ _ := by linarith only [hD,hV]
  · rename_i a
    exact ⟨HK i a,(dk i a).trans (by linarith only [q0,hV])⟩
  · rename_i a b
    exact ⟨HΓ a b,(dΓ a b).trans (by linarith only [q0,hD])⟩

end
end EMClassification
#print axioms EMClassification.norm_original_CutConnection_ordinary_derivative_price

