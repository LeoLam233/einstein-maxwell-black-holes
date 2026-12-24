import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! Uniform operator prices for the true Schauder frame
and inverse. The estimate uses the original principal
form and its Cholesky Gram, never a fitted background. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_matrix_coordinate_operator_price
    (L : SpaceModel→L[ℝ]SpaceModel) (B : ℝ) (B₀ : 0≤B)
    (h : ∀ i j,|L (endUnitAxis j) i|≤B) : ‖L‖≤9*B := by
  have ax (j : Ix3) : ‖endUnitAxis j‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
  have axImage (j : Ix3) : ‖L (endUnitAxis j)‖≤3*B := by
    conv_lhs => rw [←sum_smul_endUnitAxis (L (endUnitAxis j))]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,ax,mul_one]
    calc
      _ ≤ ∑ _ : Ix3,B := Finset.sum_le_sum (fun i _=>h i j)
      _ = _ := by simp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  conv_lhs => rw [←sum_smul_endUnitAxis x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Ix3,‖x‖*(3*B) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      have X : |x j|≤‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      exact mul_le_mul X (axImage j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem actualGraph_uniform_physical_cholesky_prices
    (A : Matrix Ix3 Ix3 ℝ) (ℓ B : ℝ) (hℓ : 0<ℓ) (_B₀ : 0≤B)
    (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i≤B)
    (pos : ∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic A (fun i=>v i)) :
    let L := (actualSpinCoframe A).transpose
    let P := (actualSpinCoframe A)⁻¹
    (∀ i j,|L i j|≤Real.sqrt B) ∧ (∀ i j,|P i j|≤Real.sqrt (1/ℓ)) := by
  intro L P
  have PD (q : Tangent) (hq : q≠0) : 0<spinPhysicalQuadratic A q := by
    let v : SpaceModel := WithLp.toLp 2 q
    have hv : v≠0 := fun e=>hq (congrArg WithLp.ofLp e)
    exact (mul_pos hℓ (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (pos v)
  obtain ⟨gram,_⟩ := actual_spin_coframe_gram_positive A sym PD
  obtain ⟨_,_,I⟩ := actualGraph_positive_cholesky_normalized_frame A sym PD
  refine ⟨?_,?_⟩
  · intro i j
    have E := congrArg (fun Q : Matrix Ix3 Ix3 ℝ=>Q i i) gram
    have eq : (∑ k : Ix3,L i k*L i k)=A i i := E
    have T : (L i j)^2≤∑ k : Ix3,L i k*L i k := by
      simpa only [pow_two] using Finset.single_le_sum
        (f:=fun k : Ix3=>L i k*L i k) (fun k _=>mul_self_nonneg (L i k)) (Finset.mem_univ j)
    rw [eq] at T
    have P := Real.sqrt_le_sqrt (T.trans (diag i))
    rwa [Real.sqrt_sq_eq_abs] at P
  · intro i j
    let v : SpaceModel := WithLp.toLp 2 (fun k=>P k j)
    have E : spinPhysicalQuadratic A (fun k=>v k)=1 := by
      have Z := congrArg (fun Q : Matrix Ix3 Ix3 ℝ=>Q j j) I
      rw [Matrix.one_apply_eq] at Z
      calc
        _ = (P.transpose*A*P) j j := by
          show (∑ k : Ix3,∑ l : Ix3,A k l*P k j*P l j)=_
          rw [Matrix.mul_apply,Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          rw [Matrix.mul_apply,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [Matrix.transpose_apply]
          ring
        _ = 1 := Z
    have D := pos v
    rw [E] at D
    have h : ‖v‖^2≤1/ℓ := (le_div_iff₀ hℓ).mpr (by linarith only [D])
    have Y := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (norm_nonneg _)] at Y
    have T : |P i j|≤‖v‖ := by simpa only [v,Real.norm_eq_abs] using PiLp.norm_apply_le v i
    exact T.trans Y

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_matrix_coordinate_operator_price
#print axioms EMClassification.Tod4.actualGraph_uniform_physical_cholesky_prices
