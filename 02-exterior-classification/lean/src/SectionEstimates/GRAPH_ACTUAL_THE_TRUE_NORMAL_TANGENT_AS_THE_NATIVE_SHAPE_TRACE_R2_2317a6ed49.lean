import TOD4_TOD5_GRAPH_ACTUAL_THE_COROTATING_DEGENERATE_MODEL_HAS_TIME_INDEPENDENT_DENSITY_AND_UNSHIFTED_INVERSE_CLOCK_R2
import NULL_AREA_DIVERGENCE_TRACE_R2
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_one_axis_block_multiplies_the_two_own_blocks {n : ℕ}
    (a b : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    actualGraphOneAxisBlock a A*actualGraphOneAxisBlock b B=actualGraphOneAxisBlock (a*b) (A*B) := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,actualGraphOneAxisBlock]

theorem actualGraph_one_axis_block_identity {n : ℕ} :
    actualGraphOneAxisBlock (1:ℝ) (1:Matrix (Fin n) (Fin n) ℝ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
    simp [actualGraphOneAxisBlock,Matrix.one_apply,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

/-- The ambient coordinate trace in the actual physical
normal-tangent frame is the same trace of the tangential
shape endomorphism. The normal term vanishes by the real
unit-normal derivative, not by formal cancellation of the
time component of an unrelated coordinate divergence. -/
theorem actualGraph_the_true_ambient_trace_equals_the_induced_shape_contraction_in_its_unit_normal_and_physical_tangent_frame
    (G C D : Matrix Ix4 Ix4 ℝ) (h k : Matrix Ix3 Ix3 ℝ)
    (H : IsUnit h.det)
    (gram : C.transpose*G*C=actualGraphOneAxisBlock (-1) h)
    (normal₀ : (C.transpose*G*D*C) 0 0=0)
    (tangent : ∀ i j : Ix3,(C.transpose*G*D*C) i.succ j.succ=k i j) :
    D.trace=(h⁻¹*k).trace := by
  have h₀ := isUnit_iff_ne_zero.mp H
  have det : (C.transpose*G*C).det≠0 := by
    rw [gram,actualGraph_one_axis_block_exact_determinant]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) h₀
  have C₀ : C.det≠0 := by
    intro X
    rw [Matrix.det_mul, X, mul_zero] at det
    exact det rfl
  have cU := isUnit_iff_ne_zero.mpr C₀
  let W := C⁻¹*D*C
  let Y := C.transpose*G*D*C
  let P := actualGraphOneAxisBlock (-1) (h⁻¹)
  have R : D.trace=W.trace := by
    change D.trace=(C⁻¹*D*C).trace
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.mul_nonsing_inv C cU,Matrix.one_mul]
  have P₀ : P*(C.transpose*G*C)=1 := by
    rw [gram]
    change actualGraphOneAxisBlock (-1) (h⁻¹)*actualGraphOneAxisBlock (-1) h=1
    rw [actualGraph_one_axis_block_multiplies_the_two_own_blocks,Matrix.nonsing_inv_mul h H]
    norm_num [actualGraph_one_axis_block_identity]
  have eq : (C.transpose*G*C)*W=Y := by
    dsimp only [W,Y]
    calc
      _ = ((C.transpose*G)*(C*C⁻¹))*D*C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv C cU,Matrix.mul_one]
  have W' : W=P*Y := by
    rw [←eq,←Matrix.mul_assoc,P₀,Matrix.one_mul]
  have top : (P*Y) 0 0=0 := by
    change (∑ i : Ix4,P 0 i*Y i 0)=_
    rw [Fin.sum_univ_succ]
    simp [P,Y,actualGraphOneAxisBlock,normal₀]
  have spat (i : Ix3) : (P*Y) i.succ i.succ=(h⁻¹*k) i i := by
    change (∑ j : Ix4,P i.succ j*Y j i.succ)=_
    rw [Fin.sum_univ_succ,Matrix.mul_apply]
    simp [P,Y,actualGraphOneAxisBlock,tangent]
  rw [R,W',Matrix.trace,Fin.sum_univ_succ]
  change (P*Y) 0 0+(∑ i : Ix3,(P*Y) i.succ i.succ)=(h⁻¹*k).trace
  rw [top,zero_add]
  exact Finset.sum_congr rfl (fun i _=>spat i)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_one_axis_block_multiplies_the_two_own_blocks
#print axioms EMClassification.Tod4.actualGraph_one_axis_block_identity
#print axioms EMClassification.Tod4.actualGraph_the_true_ambient_trace_equals_the_induced_shape_contraction_in_its_unit_normal_and_physical_tangent_frame
