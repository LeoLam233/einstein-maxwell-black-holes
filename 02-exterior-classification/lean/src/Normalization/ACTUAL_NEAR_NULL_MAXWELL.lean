import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6
import TOD2_NORM_ACTUAL_STRESS_PULLBACK_R3
import NORMALIZATION_TRANSVERSE_MAXWELL_R2

/-! The cancellation uses the actual F+i*F in the actually
oriented frame (n,Y,e₁,e₂). In particular the two y-cross slots
are computed from the Hodge star, not hypothesized independently. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators Real ComplexConjugate
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 3800000

theorem norm_real_oriented_hodge_transverse_relation
    (F : FourMatrix) (alt : ∀i j,F i j= -F j i) :
    let W := complexPhysicalPair F (physicalPointDual ηLorentzFour F 1)
    W 1 2= -Complex.I*W 0 3 ∧ W 1 3=Complex.I*W 0 2 := by
  let e : Ix3→ℝ := ![F 0 1,F 0 2,F 0 3]
  let b : Ix3→ℝ := ![F 2 3,F 3 1,F 1 2]
  have hF : F=orthoEM2 e b := orthoEM2_general_skew F alt
  dsimp only
  rw [hF,actualHodge_flat_electric_magnetic,one_smul]
  constructor <;> apply Complex.ext <;>
    simp [complexPhysicalPair,orthoEM2,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]

theorem norm_actual_EM_manuscript_transverse_cancellation
    (G F J : FourMatrix) (s N β f : ℝ) (hs : s=1 ∨ s= -1) (hG : G.det<0)
    (oriented : 0<s*J.det) (met : ηLorentzFour=J.transpose*G*J)
    (hF : ∀i j,F i j= -F j i) (gap : N^2-β^2=f) (hp : 0<N+β) :
    let FF := J.transpose*F*J
    let StarFF := J.transpose*(physicalPointDual G F s)*J
    let W := complexPhysicalPair FF StarFF
    ((N:ℂ)*W 0 2+β*W 1 2)+Complex.I*((N:ℂ)*W 0 3+β*W 1 3)=
      ((f/(N+β):ℝ):ℂ)*(W 0 2+Complex.I*W 0 3) := by
  intro FF StarFF W
  have hη : ηLorentzFour.det<0 := by rw [ηLorentzFour_det]; norm_num
  have ff : ∀i j,FF i j= -FF j i := by
    intro i j
    have T := norm_actual_Faraday_frame_alt J.transpose F hF i j
    unfold normFramePullMat at T
    rw [Matrix.transpose_transpose] at T
    exact T
  have star : physicalPointDual ηLorentzFour FF 1=StarFF :=
    physicalPointDual_covariant G ηLorentzFour F FF J 1 s (Or.inl rfl) hs hG hη met rfl
      (by simpa only [one_mul] using oriented)
  have w₀ (i j : Ix4) : W i j=complexPhysicalPair FF (physicalPointDual ηLorentzFour FF 1) i j :=
    congrArg (fun A:FourMatrix=>complexPhysicalPair FF A i j) star.symm
  obtain ⟨a,b⟩ := norm_real_oriented_hodge_transverse_relation FF ff
  have a₁ : W 1 2= -Complex.I*W 0 3 := by rw [w₀ 1 2,w₀ 0 3]; exact a
  have b₁ : W 1 3= Complex.I*W 0 2 := by rw [w₀ 1 3,w₀ 0 2]; exact b
  rw [a₁,b₁]
  calc
    _ = ((N:ℂ)*W 0 2-Complex.I*β*W 0 3)+
      Complex.I*((N:ℂ)*W 0 3+Complex.I*β*W 0 2) := by ring
    _ = _ := killingTail_transverse_maxwell N β f gap hp (W 0 2) (W 0 3)

end
end EMClassification
#print axioms EMClassification.norm_real_oriented_hodge_transverse_relation
#print axioms EMClassification.norm_actual_EM_manuscript_transverse_cancellation
