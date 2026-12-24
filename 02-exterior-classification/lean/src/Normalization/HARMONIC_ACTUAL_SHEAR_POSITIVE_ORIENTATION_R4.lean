import TOD2_NORM_HARMONIC_ACTUAL_ORBIT_INVERSE_CINFTY_R2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-! Positivity, not merely nonvanishing, of the actual Jacobian
of a small Euclidean shear. Homotopy from the real identity keeps
the same oriented basis and pays no stronger smallness. -/
namespace EMClassification
open Set Filter Module
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {E ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

theorem norm_actual_small_shear_matrix_det_positive
    (b:Basis ι ℝ E) (B:E→L[ℝ]E) (hB:‖B‖<1) :
    0<(LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E+B).toLinearMap).det := by
  let A := fun t:ℝ=>ContinuousLinearMap.id ℝ E+t • B
  let M := fun t:ℝ=>LinearMap.toMatrix b b (A t).toLinearMap
  let d := fun t:ℝ=>(M t).det
  have MC : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold M A
    simp only [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,add_apply,smul_apply,ContinuousLinearMap.id_apply]
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have DC : Continuous d := by
    unfold d
    simp only [Matrix.det_apply']
    exact continuous_finsetSum _ (fun σ _=>continuous_const.mul
      (continuous_finsetProd _ (fun i _=> (continuous_apply i).comp ((continuous_apply (σ i)).comp MC))))
  have d0 : d 0=1 := by
    unfold d M A
    simp
  have nz (t:ℝ) (T:t∈Icc (0:ℝ) 1) : d t≠0 := by
    have G : ‖t • B‖<1 := by
      rw [norm_smul,Real.norm_of_nonneg T.1]
      exact (mul_le_mul_of_nonneg_right T.2 (norm_nonneg B)).trans_lt (by simpa only [one_mul] using hB)
    obtain ⟨V,EV⟩ := norm_actual_unit_plus_small_real_operator (t • B) G
    have Y : (A t).toLinearMap=V.toLinearEquiv.toLinearMap := by
      exact congrArg ContinuousLinearMap.toLinearMap EV.symm
    unfold d M
    rw [Y]
    exact (isUnit_iff_ne_zero.mp (V.toLinearEquiv.isUnit_det b b))
  have pos : 0<d 1 := by
    by_contra! Q
    have zero : (0:ℝ)∈Icc (d 1) (d 0) := ⟨Q,by rw [d0];norm_num⟩
    obtain ⟨t,T,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) DC.continuousOn zero
    exact nz t T e
  simpa only [d,M,A,one_smul] using pos

end
end EMClassification
#print axioms EMClassification.norm_actual_small_shear_matrix_det_positive
