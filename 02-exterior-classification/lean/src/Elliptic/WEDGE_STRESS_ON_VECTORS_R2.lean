import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2

/-! Three-slot evaluation of the real two-form product in the C30R
Maxwell–Ricci wedge.  Both factors and the generator are transformed
by the same real tangent map, valid even where the generator is null. -/
namespace EMClassification.Tod4
open scoped BigOperators Matrix
noncomputable section

abbrev RealFrameSlots := Ix4 → ℝ

def frameUnit (i : Ix4) : RealFrameSlots := Pi.single i 1

def frameTwoEval (F : FourMatrix) (u v : RealFrameSlots) : ℝ :=
  u ⬝ᵥ (F *ᵥ v)

theorem frameTwoEval_read (F : FourMatrix) (u v : RealFrameSlots) :
    frameTwoEval F u v = ∑ a : Ix4, ∑ b : Ix4, u a*v b*F a b := by
  simp only [frameTwoEval,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem frameTwoEval_axes (F : FourMatrix) (i j : Ix4) :
    frameTwoEval F (frameUnit i) (frameUnit j) = F i j := by
  classical
  rw [frameTwoEval_read]
  simp [frameUnit,Pi.single_apply,ite_mul, mul_ite]

theorem frameTwoEval_contraction (F : FourMatrix) (T : RealFrameSlots) (i : Ix4) :
    frameTwoEval F T (frameUnit i) = ∑ a : Ix4, T a*F a i := by
  classical
  rw [frameTwoEval_read]
  simp [frameUnit,Pi.single_apply,ite_mul, mul_ite]

theorem frameTwoEval_add_right (F : FourMatrix) (u v w : RealFrameSlots) :
    frameTwoEval F u (v+w) = frameTwoEval F u v + frameTwoEval F u w := by
  simp only [frameTwoEval_read,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem frameTwoEval_add_left (F : FourMatrix) (u v w : RealFrameSlots) :
    frameTwoEval F (u+v) w = frameTwoEval F u w + frameTwoEval F v w := by
  simp only [frameTwoEval_read,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem frameTwoEval_smul_right (F : FourMatrix) (r : ℝ) (u v : RealFrameSlots) :
    frameTwoEval F u (r • v) = r*frameTwoEval F u v := by
  simp only [frameTwoEval_read,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem frameTwoEval_smul_left (F : FourMatrix) (r : ℝ) (u v : RealFrameSlots) :
    frameTwoEval F (r • u) v = r*frameTwoEval F u v := by
  simp only [frameTwoEval_read,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem frameTwoEval_pull (J F : FourMatrix) (u v : RealFrameSlots) :
    frameTwoEval (J.transpose*F*J) u v = frameTwoEval F (J *ᵥ u) (J *ᵥ v) := by
  unfold frameTwoEval
  rw [← Matrix.mulVec_mulVec v (J.transpose*F) J,
    ← Matrix.mulVec_mulVec (J *ᵥ v) J.transpose F,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

def frameWedge₁₂ (A B : FourMatrix) (T u v w : RealFrameSlots) : ℝ :=
  frameTwoEval A T u*frameTwoEval B v w +
  frameTwoEval A T v*frameTwoEval B w u +
  frameTwoEval A T w*frameTwoEval B u v

def frameMaxwellWedgeImag (F G : FourMatrix) (T u v w : RealFrameSlots) : ℝ :=
  frameWedge₁₂ F G T u v w - frameWedge₁₂ G F T u v w

def frameMaxwellWedgeRe (F G : FourMatrix) (T u v w : RealFrameSlots) : ℝ :=
  frameWedge₁₂ F F T u v w + frameWedge₁₂ G G T u v w

theorem frameMaxwellWedge_pull (J F G : FourMatrix) (T u v w : RealFrameSlots) :
    frameMaxwellWedgeImag (J.transpose*F*J) (J.transpose*G*J) T u v w =
      frameMaxwellWedgeImag F G (J *ᵥ T) (J *ᵥ u) (J *ᵥ v) (J *ᵥ w) ∧
    frameMaxwellWedgeRe (J.transpose*F*J) (J.transpose*G*J) T u v w =
      frameMaxwellWedgeRe F G (J *ᵥ T) (J *ᵥ u) (J *ᵥ v) (J *ᵥ w) := by
  constructor <;> simp only [frameMaxwellWedgeImag,frameMaxwellWedgeRe,frameWedge₁₂,frameTwoEval_pull]

def frameWedgeImagFirst (F G : FourMatrix) (T v w : RealFrameSlots) :
    RealFrameSlots →ₗ[ℝ] ℝ where
  toFun u := frameMaxwellWedgeImag F G T u v w
  map_add' u z := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_add_left,frameTwoEval_add_right]
    ring
  map_smul' c u := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_smul_left,frameTwoEval_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

def frameWedgeImagSecond (F G : FourMatrix) (T u w : RealFrameSlots) :
    RealFrameSlots →ₗ[ℝ] ℝ where
  toFun v := frameMaxwellWedgeImag F G T u v w
  map_add' v z := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_add_left,frameTwoEval_add_right]
    ring
  map_smul' c v := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_smul_left,frameTwoEval_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

def frameWedgeImagThird (F G : FourMatrix) (T u v : RealFrameSlots) :
    RealFrameSlots →ₗ[ℝ] ℝ where
  toFun w := frameMaxwellWedgeImag F G T u v w
  map_add' w z := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_add_left,frameTwoEval_add_right]
    ring
  map_smul' c w := by
    simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_smul_left,frameTwoEval_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem frameUnits_expand (u : RealFrameSlots) : (∑ a : Ix4, u a • frameUnit a) = u := by
  funext a
  classical
  simp [frameUnit,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem frameLinearAxis_expand (L : RealFrameSlots →ₗ[ℝ] ℝ) (u : RealFrameSlots) :
    L u = ∑ a : Ix4, u a * L (frameUnit a) := by
  calc
    _ = L (∑ a : Ix4, u a • frameUnit a) := congrArg L (frameUnits_expand u).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

theorem frameMaxwellWedgeImag_expand (F G : FourMatrix) (T u v w : RealFrameSlots) :
    frameMaxwellWedgeImag F G T u v w =
      ∑ i : Ix4, ∑ j : Ix4, ∑ k : Ix4, u i*v j*w k*
        frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit j) (frameUnit k) := by
  have h₁ (u v w : RealFrameSlots) :
      frameMaxwellWedgeImag F G T u v w =
        ∑ i : Ix4, u i * frameMaxwellWedgeImag F G T (frameUnit i) v w :=
    frameLinearAxis_expand (frameWedgeImagFirst F G T v w) u
  have h₂ (u v w : RealFrameSlots) :
      frameMaxwellWedgeImag F G T u v w =
        ∑ j : Ix4, v j * frameMaxwellWedgeImag F G T u (frameUnit j) w :=
    frameLinearAxis_expand (frameWedgeImagSecond F G T u w) v
  have h₃ (u v w : RealFrameSlots) :
      frameMaxwellWedgeImag F G T u v w =
        ∑ k : Ix4, w k * frameMaxwellWedgeImag F G T u v (frameUnit k) :=
    frameLinearAxis_expand (frameWedgeImagThird F G T u v) w
  rw [h₁]
  apply Finset.sum_congr rfl; intro i _
  rw [h₂,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [h₃,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  ring

theorem frameMaxwellWedgeImag_swap_first
    (F G : FourMatrix) (T : RealFrameSlots) (i j k : Ix4)
    (hF : ∀ a b, F a b = -F b a) (hG : ∀ a b, G a b = -G b a) :
    frameMaxwellWedgeImag F G T (frameUnit j) (frameUnit i) (frameUnit k) =
      -frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit j) (frameUnit k) := by
  simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_axes,
    hF i k,hF k j,hF j i,hG i k,hG k j,hG j i]
  ring

theorem frameMaxwellWedgeImag_swap_second
    (F G : FourMatrix) (T : RealFrameSlots) (i j k : Ix4)
    (hF : ∀ a b, F a b = -F b a) (hG : ∀ a b, G a b = -G b a) :
    frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit k) (frameUnit j) =
      -frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit j) (frameUnit k) := by
  simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_axes,
    hF k j,hF j i,hF i k,hG k j,hG j i,hG i k]
  ring

theorem threeForm_zero_on_basis
    (Z : Ix4 → Ix4 → Ix4 → ℝ)
    (h₁ : ∀ i j k, Z j i k = -Z i j k)
    (h₂ : ∀ i j k, Z i k j = -Z i j k)
    (h012 : Z 0 1 2 = 0) (h013 : Z 0 1 3 = 0)
    (h023 : Z 0 2 3 = 0) (h123 : Z 1 2 3 = 0) (i j k : Ix4) :
    Z i j k = 0 := by
  have hz₁ (i k : Ix4) : Z i i k = 0 := by linarith only [h₁ i i k]
  have hz₂ (i j : Ix4) : Z i j j = 0 := by linarith only [h₂ i j j]
  have hz₃ (i j : Ix4) : Z i j i = 0 := by rw [h₂ i i j,hz₁,neg_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact hz₁ 0 0
  · exact hz₁ 0 1
  · exact hz₁ 0 2
  · exact hz₁ 0 3
  · exact hz₃ 0 1
  · exact hz₂ 0 1
  · exact h012
  · exact h013
  · exact hz₃ 0 2
  · change Z 0 2 1 = 0
    rw [h₂ 0 1 2,h012,neg_zero]
  · exact hz₂ 0 2
  · exact h023
  · exact hz₃ 0 3
  · change Z 0 3 1 = 0
    rw [h₂ 0 1 3,h013,neg_zero]
  · change Z 0 3 2 = 0
    rw [h₂ 0 2 3,h023,neg_zero]
  · exact hz₂ 0 3
  · exact hz₂ 1 0
  · exact hz₃ 1 0
  · change Z 1 0 2 = 0
    rw [h₁ 0 1 2,h012,neg_zero]
  · change Z 1 0 3 = 0
    rw [h₁ 0 1 3,h013,neg_zero]
  · exact hz₁ 1 0
  · exact hz₁ 1 1
  · exact hz₁ 1 2
  · exact hz₁ 1 3
  · change Z 1 2 0 = 0
    rw [h₂ 1 0 2, h₁ 0 1 2,h012,neg_zero,neg_zero]
  · exact hz₃ 1 2
  · exact hz₂ 1 2
  · exact h123
  · change Z 1 3 0 = 0
    rw [h₂ 1 0 3, h₁ 0 1 3,h013,neg_zero,neg_zero]
  · exact hz₃ 1 3
  · change Z 1 3 2 = 0
    rw [h₂ 1 2 3,h123,neg_zero]
  · exact hz₂ 1 3
  · exact hz₂ 2 0
  · change Z 2 0 1 = 0
    rw [h₁ 0 2 1, h₂ 0 1 2,h012,neg_zero,neg_zero]
  · exact hz₃ 2 0
  · change Z 2 0 3 = 0
    rw [h₁ 0 2 3,h023,neg_zero]
  · change Z 2 1 0 = 0
    rw [h₁ 1 2 0, h₂ 1 0 2, h₁ 0 1 2,h012,neg_zero,neg_zero,neg_zero]
  · exact hz₂ 2 1
  · exact hz₃ 2 1
  · change Z 2 1 3 = 0
    rw [h₁ 1 2 3,h123,neg_zero]
  · exact hz₁ 2 0
  · exact hz₁ 2 1
  · exact hz₁ 2 2
  · exact hz₁ 2 3
  · change Z 2 3 0 = 0
    rw [h₂ 2 0 3, h₁ 0 2 3,h023,neg_zero,neg_zero]
  · change Z 2 3 1 = 0
    rw [h₂ 2 1 3, h₁ 1 2 3,h123,neg_zero,neg_zero]
  · exact hz₃ 2 3
  · exact hz₂ 2 3
  · exact hz₂ 3 0
  · change Z 3 0 1 = 0
    rw [h₁ 0 3 1, h₂ 0 1 3,h013,neg_zero,neg_zero]
  · change Z 3 0 2 = 0
    rw [h₁ 0 3 2, h₂ 0 2 3,h023,neg_zero,neg_zero]
  · exact hz₃ 3 0
  · change Z 3 1 0 = 0
    rw [h₁ 1 3 0, h₂ 1 0 3, h₁ 0 1 3,h013,neg_zero,neg_zero,neg_zero]
  · exact hz₂ 3 1
  · change Z 3 1 2 = 0
    rw [h₁ 1 3 2, h₂ 1 2 3,h123,neg_zero,neg_zero]
  · exact hz₃ 3 1
  · change Z 3 2 0 = 0
    rw [h₁ 2 3 0, h₂ 2 0 3, h₁ 0 2 3,h023,neg_zero,neg_zero,neg_zero]
  · change Z 3 2 1 = 0
    rw [h₁ 2 3 1, h₂ 2 1 3, h₁ 1 2 3,h123,neg_zero,neg_zero,neg_zero]
  · exact hz₂ 3 2
  · exact hz₃ 3 2
  · exact hz₁ 3 0
  · exact hz₁ 3 1
  · exact hz₁ 3 2
  · exact hz₁ 3 3

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.frameTwoEval_axes
#print axioms EMClassification.Tod4.frameTwoEval_pull
#print axioms EMClassification.Tod4.frameMaxwellWedge_pull
#print axioms EMClassification.Tod4.frameMaxwellWedgeImag_expand

#print axioms EMClassification.Tod4.threeForm_zero_on_basis
