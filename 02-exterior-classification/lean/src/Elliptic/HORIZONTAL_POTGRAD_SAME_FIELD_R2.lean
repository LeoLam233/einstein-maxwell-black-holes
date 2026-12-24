import TOD4_WEDGE_STRESS_ON_VECTORS_R2
import TOD4_LORENTZ_HODGE_SQUARE_R6
import TOD4_HORIZONTAL_CONTACT_SLOT_R3

/-! C30R (potgrad), the horizontal electric and magnetic contractions
of actual F and *F in one positive normal frame. No division by N;
the frame spatial coefficients of F,*F are the regular face data. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped BigOperators Matrix
noncomputable section

def horizontalFrameY (N : ℝ) (X : V3) : RealFrameSlots := Fin.cases N X

theorem horizontalPotGrad_orthonormal
    (N : ℝ) (X E B : V3) (i : Ix3) :
    frameTwoEval (orthoEM2 (-E) (-B)) (horizontalFrameY N X) (frameUnit i.succ) =
      horizontalElectricDerivative N X E B i ∧
    frameTwoEval (orthoEM2 (-B) E) (horizontalFrameY N X) (frameUnit i.succ) =
      horizontalMagneticDerivative N X E B i := by
  rw [frameTwoEval_contraction,frameTwoEval_contraction]
  constructor <;> fin_cases i <;>
    simp [Fin.sum_univ_succ,horizontalFrameY,orthoEM2,horizontalElectricDerivative,
      horizontalMagneticDerivative,cross3,smul_eq_mul] <;> ring

theorem actualHorizontalPotGrad_in_normal_frame
    (g F J : FourMatrix) (s N : ℝ) (X : V3)
    (hs : s=1 ∨ s = -1) (hg : g.det < 0)
    (hJ : 0 < s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (hF : ∀ i j, F i j = -F j i) :
    let U := horizontalFrameY N X
    let E0 := J.transpose*F*J
    let B0 := J.transpose*physicalPointDual g F s*J
    let E : V3 := fun i => -E0 0 i.succ
    let B : V3 := fun i => -B0 0 i.succ
    ∀ i : Ix3,
      frameTwoEval F (J *ᵥ U) (J *ᵥ frameUnit i.succ) =
        horizontalElectricDerivative N X E B i ∧
      frameTwoEval (physicalPointDual g F s) (J *ᵥ U) (J *ᵥ frameUnit i.succ) =
        horizontalMagneticDerivative N X E B i := by
  let U := horizontalFrameY N X
  let E0 := J.transpose*F*J
  let G := physicalPointDual g F s
  let B0 := J.transpose*G*J
  let E : V3 := fun i => -E0 0 i.succ
  let B : V3 := fun i => -B0 0 i.succ
  let b : V3 := ![E0 2 3,E0 3 1,E0 1 2]
  have hF' : F.transpose = -F := by
    ext i j
    exact hF j i
  have hSkT : E0.transpose = -E0 := by
    unfold E0
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hF']
    noncomm_ring
  have hSk (i j : Ix4) : E0 i j = -E0 j i :=
    congrArg (fun A : FourMatrix => A j i) hSkT
  have hE : E0 = orthoEM2 (-E) b := by
    rw [orthoEM2_general_skew E0 hSk]
    congr 1
    funext i
    fin_cases i <;> simp [E]
  have hEta : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hH : B0 = orthoEM2 b E := by
    have h := physicalPointDual_covariant g ηLorentzFour F E0 J 1 s
      (Or.inl rfl) hs hg hEta hm rfl (by simpa only [one_mul] using hJ)
    change physicalPointDual ηLorentzFour E0 1 = B0 at h
    rw [←h,hE,actualHodge_flat_electric_magnetic,one_smul]
    congr 1
    funext i
    simp
  have hb : b = -B := by
    funext i
    change b i = -(-(B0 0 i.succ))
    rw [neg_neg,hH]
    fin_cases i <;> simp [orthoEM2]
  dsimp only
  intro i
  have h1 := (frameTwoEval_pull J F U (frameUnit i.succ)).symm
  have h2 := (frameTwoEval_pull J G U (frameUnit i.succ)).symm
  change frameTwoEval F (J *ᵥ U) (J *ᵥ frameUnit i.succ) =
      horizontalElectricDerivative N X E B i ∧
    frameTwoEval G (J *ᵥ U) (J *ᵥ frameUnit i.succ) =
      horizontalMagneticDerivative N X E B i
  rw [h1,h2]
  change frameTwoEval E0 U (frameUnit i.succ) = _ ∧ frameTwoEval B0 U (frameUnit i.succ) = _
  rw [hE,hH,hb]
  exact horizontalPotGrad_orthonormal N X E B i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalPotGrad_orthonormal
#print axioms EMClassification.Tod4.actualHorizontalPotGrad_in_normal_frame