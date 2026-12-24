import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_LAPLACIAN_COVARIANCE_R2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The actual maximal trace and squared shape trace survive
the induced normal rechart. The same two pulled graph forms
use one and the same true ordinary Jacobian. -/
namespace EMClassification.Tod4
open Matrix
noncomputable section

theorem actualGraph_same_induced_shape_rechart_conjugacy
    (h K J : Matrix Ix3 Ix3 ℝ) (hd : IsUnit h.det) (jd : IsUnit J.det) :
    let h' := J.transpose*h*J
    let K' := J.transpose*K*J
    (h')⁻¹*K'=J⁻¹*(h⁻¹*K)*J := by
  intro h' K'
  have jtd : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact jd
  have hp : IsUnit h'.det := by
    change IsUnit (J.transpose*h*J).det
    rw [Matrix.det_mul,Matrix.det_mul]
    exact (jtd.mul hd).mul jd
  let A := J⁻¹*h⁻¹*(J.transpose)⁻¹
  have L : A*h'=1 := by
    change (J⁻¹*h⁻¹*(J.transpose)⁻¹)*(J.transpose*h*J)=1
    calc
      _ = J⁻¹*(h⁻¹*((J.transpose)⁻¹*(J.transpose*(h*J)))) := by simp only [Matrix.mul_assoc]
      _ = J⁻¹*(h⁻¹*(h*J)) := by rw [←Matrix.mul_assoc (J.transpose)⁻¹,Matrix.nonsing_inv_mul _ jtd,Matrix.one_mul]
      _ = 1 := by rw [←Matrix.mul_assoc h⁻¹,Matrix.nonsing_inv_mul h hd,Matrix.one_mul,Matrix.nonsing_inv_mul J jd]
  have Aread : (h')⁻¹=A := by
    calc
      _ = 1*(h')⁻¹ := (one_mul _).symm
      _ = (A*h')*(h')⁻¹ := by rw [L]
      _ = A := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hp,Matrix.mul_one]
  rw [Aread]
  change (J⁻¹*h⁻¹*(J.transpose)⁻¹)*(J.transpose*K*J)=J⁻¹*(h⁻¹*K)*J
  calc
    _ = J⁻¹*(h⁻¹*((J.transpose)⁻¹*(J.transpose*(K*J)))) := by simp only [Matrix.mul_assoc]
    _ = J⁻¹*(h⁻¹*(K*J)) := by rw [←Matrix.mul_assoc (J.transpose)⁻¹,Matrix.nonsing_inv_mul _ jtd,Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem actualGraph_same_induced_shape_rechart_preserves_two_traces
    (h K J : Matrix Ix3 Ix3 ℝ) (hd : IsUnit h.det) (jd : IsUnit J.det) :
    let H := h⁻¹*K
    let h' := J.transpose*h*J
    let K' := J.transpose*K*J
    let H' := (h')⁻¹*K'
    H'.trace=H.trace ∧ (H'*H').trace=(H*H).trace := by
  intro H h' K' H'
  have E : H'=J⁻¹*H*J := actualGraph_same_induced_shape_rechart_conjugacy h K J hd jd
  have I (D : Matrix Ix3 Ix3 ℝ) : (J⁻¹*D*J).trace=D.trace := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ jd,Matrix.one_mul]
  have E' : H'*H'=J⁻¹*(H*H)*J := by
    rw [E]
    calc
      _ = J⁻¹*(H*(J*(J⁻¹*(H*J)))) := by simp only [Matrix.mul_assoc]
      _ = J⁻¹*(H*(H*J)) := by rw [←Matrix.mul_assoc J,Matrix.mul_nonsing_inv _ jd,Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [E',E,I,I]
  exact ⟨rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_induced_shape_rechart_conjugacy
#print axioms EMClassification.Tod4.actualGraph_same_induced_shape_rechart_preserves_two_traces
