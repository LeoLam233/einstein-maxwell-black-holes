import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import C30RSeatHorizontalTrueOrthonormal

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SwitchedFlux Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

/-- Components of the actual curvature two-form after the same
oriented spatial Gram normalization as its Maxwell fields. -/
def c30rTod5NativeCurvatureVector (Ω : Matrix Ix3 Ix3 ℝ) : V3 :=
  ![Ω 1 2,Ω 2 0,Ω 0 1]

theorem c30rTod5_a_true_alternating_curvature_is_the_skew_matrix_of_its_same_normalized_vector
    (Ω : Matrix Ix3 Ix3 ℝ) (skew : ∀ i k,Ω i k= -Ω k i) :
    horizontalCurvatureMatrix (c30rTod5NativeCurvatureVector Ω)=Ω := by
  have q₀ : Ω 0 0=0 := by linarith only [skew 0 0]
  have q₁ : Ω 1 1=0 := by linarith only [skew 1 1]
  have q₂ : Ω 2 2=0 := by linarith only [skew 2 2]
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [horizontalCurvatureMatrix,c30rTod5NativeCurvatureVector,Matrix.of_apply,
      q₀,q₁,q₂,skew 1 0,skew 2 1,skew 0 2]

private theorem c30rTod5_the_same_spatial_basis_congruence_preserves_curvature_alternation
    (Ω C : Matrix Ix3 Ix3 ℝ) (skew : ∀ i k,Ω i k= -Ω k i) :
    ∀ i k,(C.transpose*Ω*C) i k= -(C.transpose*Ω*C) k i := by
  have E : Ω.transpose= -Ω := by ext i k; exact skew k i
  have T : (C.transpose*Ω*C).transpose= -(C.transpose*Ω*C) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,E,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  exact fun i k=>congrArg (fun H : Matrix Ix3 Ix3 ℝ=>H k i) T

/-- Read the primitive curvature identity in the native coordinate
horizontal lifts; move it to the actual orthonormal frame, and
apply the genuine oriented Lorentz Hodge row of the SAME two
Maxwell fields. This gives the manuscript's m c=B+Q with the
same physical vectors as the shifted-Killing and Raychaudhuri
equations, including when either electric potential vanishes. -/
theorem c30rTod5_actual_primitive_curvature_and_its_same_Maxwell_normal_rows_produce_mc
    (g F F₁ : Cov2) (z n : SpaceTimeModel) (E : Ix3→SpaceTimeModel)
    (C Ω : Matrix Ix3 Ix3 ℝ) (m p j ε : ℝ)
    (eps : ε=1 ∨ ε= -1) (gd : (g z).det<0)
    (alt : ∀ i k,F z i k= -F z k i) (alt₁ : ∀ i k,F₁ z i k= -F₁ z k i)
    (curvAlt : ∀ i k,Ω i k= -Ω k i) :
    let e := fun i : Ix3=>∑ k,C k i • E k
    let T := Fin.cases n e
    let J := (normFrameRows T).transpose
    let star₁ := fun y=>physicalPointDual (g y) (F₁ y) ε
    let B := actualPairMagneticWritten g F z J ε
    let E₁ := actualPairElectricWritten F₁ z J
    let B₁ := actualPairMagneticWritten g F₁ z J ε
    let c := c30rTod5NativeCurvatureVector (C.transpose*Ω*C)
    0<ε*J.det →
    (∀ i k,chartB g z (T i) (T k)=normDFrame i k) →
    (∀ i k,chartB F z (E i) (E k)+p*chartB F₁ z (E i) (E k)+
      j*chartB star₁ z (E i) (E k)= -m*Ω i k) →
    B+qRaw p j E₁ B₁=m • c ∧
    horizontalCurvatureMatrix c=C.transpose*Ω*C := by
  intro e T J star₁ B E₁ B₁ c orient frame curl
  have met : ηLorentzFour=J.transpose*g z*J := by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using
      (norm_frame_gram_from_actual_ortho g z T frame).symm
  have hc : horizontalCurvatureMatrix c=C.transpose*Ω*C :=
    c30rTod5_a_true_alternating_curvature_is_the_skew_matrix_of_its_same_normalized_vector _
      (c30rTod5_the_same_spatial_basis_congruence_preserves_curvature_alternation Ω C curvAlt)
  refine ⟨?_,hc⟩
  let A (H : Cov2) : Matrix Ix3 Ix3 ℝ := fun a b=>chartB H z (E a) (E b)
  have pull (H : Cov2) (i k : Ix3) :
      chartB H z (e i) (e k)=(C.transpose*A H*C) i k := by
    change chartB H z (∑ a,C a i • E a) (∑ b,C b k • E b)=_
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have rowAt (j : Ix3) : (C.transpose*A H) i j=
        ∑ a : Ix3,C a i*chartB H z (E a) (E j) := by
      rw [Matrix.mul_apply]
      rfl
    rw [Matrix.mul_apply]
    simp only [rowAt,Fin.sum_univ_three]
    ring
  have row (i k : Ix3) :
      chartB F z (e i) (e k)+p*chartB F₁ z (e i) (e k)+j*chartB star₁ z (e i) (e k)=
        -m*(C.transpose*Ω*C) i k := by
    have E : A F+p • A F₁+j • A star₁=(-m) • Ω := by
      ext a b
      exact curl a b
    rw [pull F,pull F₁,pull star₁]
    have X := congrArg (fun T : Matrix Ix3 Ix3 ℝ=>(C.transpose*T*C) i k) E
    simp only [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at X
    exact X
  have eq (i k : Ix3) :
      -horizontalCurvatureMatrix B i k-p*horizontalCurvatureMatrix B₁ i k+
        j*horizontalCurvatureMatrix E₁ i k= -m*horizontalCurvatureMatrix c i k := by
    have M := row i k
    have TF := norm_frame_pull_reads_actual_cov F z T i.succ k.succ
    have TF₁ := norm_frame_pull_reads_actual_cov F₁ z T i.succ k.succ
    have SF₁ := norm_frame_pull_reads_actual_cov star₁ z T i.succ k.succ
    change (J.transpose*F z*J) i.succ k.succ=chartB F z (e i) (e k) at TF
    change (J.transpose*F₁ z*J) i.succ k.succ=chartB F₁ z (e i) (e k) at TF₁
    change (J.transpose*star₁ z*J) i.succ k.succ=chartB star₁ z (e i) (e k) at SF₁
    rw [←TF,←TF₁,←SF₁,←hc] at M
    have hh := actualNormalFrame_reads_spatial_Maxwell (g z) (F z) J ε eps gd orient met alt i k
    have hh₁ := actualNormalFrame_reads_spatial_Maxwell (g z) (F₁ z) J ε eps gd orient met alt₁ i k
    change (J.transpose*F z*J) i.succ k.succ= -horizontalCurvatureMatrix B i k∧_ at hh
    change (J.transpose*F₁ z*J) i.succ k.succ= -horizontalCurvatureMatrix B₁ i k∧
      (J.transpose*star₁ z*J) i.succ k.succ=horizontalCurvatureMatrix E₁ i k at hh₁
    rw [hh.1,hh₁.1,hh₁.2] at M
    linarith only [M]
  funext i
  fin_cases i
  · have R := eq 1 2
    simp [horizontalCurvatureMatrix,qRaw,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at R ⊢
    linarith only [R]
  · have R := eq 2 0
    simp [horizontalCurvatureMatrix,qRaw,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at R ⊢
    linarith only [R]
  · have R := eq 0 1
    simp [horizontalCurvatureMatrix,qRaw,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at R ⊢
    linarith only [R]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_actual_primitive_curvature_and_its_same_Maxwell_normal_rows_produce_mc
