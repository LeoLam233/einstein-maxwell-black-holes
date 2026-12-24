import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! Move already-paid actual spacetime curvature slots from the
coordinate tangents of the same initial slice to its physical
orthonormal tangents. This route uses multilinearity only, and
does not differentiate a chosen orthonormal frame. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
local notation "F" => SpaceTimeModel

def normActualCurvatureOnFinal (G : Cov2) (x A B : F) : F→ₗ[ℝ]F :=
  ((fderiv ℝ (chartGamma G) x A B)-(fderiv ℝ (chartGamma G) x B A)+
    (chartGamma G x A).comp (chartGamma G x B)-
    (chartGamma G x B).comp (chartGamma G x A)).toLinearMap

def normActualCurvatureOuterPair (G : Cov2) (x D : F) : F→ₗ[ℝ]ℝ :=
  ((chartB G x).flip D).toLinearMap

theorem normActualCurvatureOnFinal_apply (G : Cov2) (x A B C : F) :
    normActualCurvatureOnFinal G x A B C=normChartCurvature G x A B C := rfl

theorem normActualCurvatureOuterPair_apply (G : Cov2) (x D u : F) :
    normActualCurvatureOuterPair G x D u=chartB G x u D := rfl

theorem normCurvatureOnMiddle_apply (G : Cov2) (x A C B : F) :
    normCurvatureOnMiddle G x A C B=normChartCurvature G x A B C := rfl

theorem normCurvatureOnFirst_apply (G : Cov2) (x B C A : F) :
    normCurvatureOnFirst G x B C A=normChartCurvature G x A B C := rfl

theorem norm_actual_linear_eval_finite_price {ι : Type*} [Fintype ι]
    (P : F→ₗ[ℝ]ℝ) (e : ι→F) (w : ι→ℝ) (A B : ℝ) (A0 : 0≤A)
    (ha : ∀i,|w i|≤A) (hb : ∀i,|P (e i)|≤B) :
    |P (∑i,w i • e i)|≤(Fintype.card ι:ℝ)*A*B := by
  simp only [map_sum,map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_i:ι,A*B := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]; exact mul_le_mul (ha i) (hb i) (abs_nonneg _) A0)
    _ = _ := by simp [mul_assoc]

/-- The scalar read map is kept opaque here. Thus no elaborator
comparison ever unfolds an actual connection inside a sum. -/
theorem norm_actual_linear_eval_three_with_read
    (P : F→ₗ[ℝ]ℝ) (f : F→ℝ) (R : ∀u,P u=f u)
    (e : Ix3→F) (w : Ix3→ℝ) (A B : ℝ) (A0 : 0≤A)
    (hw : ∀i,|w i|≤A) (hb : ∀i,|f (e i)|≤B) :
    |f (∑i,w i • e i)|≤(3*A)*B := by
  have X := norm_actual_linear_eval_finite_price P e w A B A0 hw (fun i=>by rw [R]; exact hb i)
  simp only [R,Fintype.card_fin,Nat.cast_ofNat] at X
  exact X
theorem norm_actual_Rm_four_finite_tangent_prices
    (G : Cov2) (x : F) (e : Ix3→F) (A B : ℝ) (hA : 0≤A)
    (each : ∀i j k l,|normLowerCurvature G x (e i) (e j) (e k) (e l)|≤B)
    (u v w z : Ix3→ℝ) (hu : ∀i,|u i|≤A) (hv : ∀i,|v i|≤A)
    (hw : ∀i,|w i|≤A) (hz : ∀i,|z i|≤A) :
    |normLowerCurvature G x (∑i,u i • e i) (∑j,v j • e j) (∑k,w k • e k) (∑l,z l • e l)|
      ≤(3*A)^4*B := by
  let U := ∑i,u i • e i
  let V := ∑i,v i • e i
  let W := ∑i,w i • e i
  let Z := ∑i,z i • e i
  let c := 3*A
  have p₀ (i j k : Ix3) : |normLowerCurvature G x (e i) (e j) (e k) Z|≤c*B := by
    let P := (chartB G x (normChartCurvature G x (e i) (e j) (e k))).toLinearMap
    exact norm_actual_linear_eval_three_with_read P
      (fun y=>normLowerCurvature G x (e i) (e j) (e k) y) (fun _=>rfl) e z A B hA hz (each i j k)
  have p₁ (i j : Ix3) : |normLowerCurvature G x (e i) (e j) W Z|≤c*(c*B) := by
    let P := (normActualCurvatureOuterPair G x Z).comp (normActualCurvatureOnFinal G x (e i) (e j))
    have read (u : F) : P u=normLowerCurvature G x (e i) (e j) u Z := by
      simp only [P,LinearMap.comp_apply,normActualCurvatureOnFinal_apply,normActualCurvatureOuterPair_apply]
      rfl
    exact norm_actual_linear_eval_three_with_read P (fun y=>normLowerCurvature G x (e i) (e j) y Z)
      read e w A (c*B) hA hw (p₀ i j)
  have p₂ (i : Ix3) : |normLowerCurvature G x (e i) V W Z|≤c*(c*(c*B)) := by
    let P := (normActualCurvatureOuterPair G x Z).comp (normCurvatureOnMiddle G x (e i) W)
    have read (u : F) : P u=normLowerCurvature G x (e i) u W Z := by
      simp only [P,LinearMap.comp_apply,normCurvatureOnMiddle_apply,normActualCurvatureOuterPair_apply]
      rfl
    exact norm_actual_linear_eval_three_with_read P (fun y=>normLowerCurvature G x (e i) y W Z)
      read e v A (c*(c*B)) hA hv (p₁ i)
  let P := (normActualCurvatureOuterPair G x Z).comp (normCurvatureOnFirst G x V W)
  have read (u : F) : P u=normLowerCurvature G x u V W Z := by
    simp only [P,LinearMap.comp_apply,normCurvatureOnFirst_apply,normActualCurvatureOuterPair_apply]
    rfl
  have out : |normLowerCurvature G x U V W Z|≤c*(c*(c*(c*B))) := by
    exact norm_actual_linear_eval_three_with_read P (fun y=>normLowerCurvature G x y V W Z)
      read e u A (c*(c*(c*B))) hA hu p₂
  exact out.trans_eq (by change (3*A)*(3*A*(3*A*(3*A*B)))=(3*A)^4*B;ring)

end
end EMClassification
#print axioms EMClassification.normActualCurvatureOnFinal_apply
#print axioms EMClassification.norm_actual_Rm_four_finite_tangent_prices
