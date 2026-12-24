import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4

/-! The ellipticity used by the compact inverse is a consequence
of the same physical positive induced metric. Its inverse is
positive by the actual change of variables v=h z. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_same_induced_inverse_symmetric_positive
    (M : Matrix Ix3 Ix3 ℝ) (U : IsUnit M.det)
    (S : M.transpose=M)
    (H : ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,M i j*v j*v i)) :
    (∀ i j,M⁻¹ i j=M⁻¹ j i) ∧
    ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,M⁻¹ i j*v j*v i) := by
  let Q := M⁻¹
  have qm : Q*M=1 := Matrix.nonsing_inv_mul M U
  have mq : M*Q=1 := Matrix.mul_nonsing_inv M U
  have qT : M*Q.transpose=1 := by
    have e := congrArg Matrix.transpose qm
    simpa only [Matrix.transpose_mul,S,Matrix.transpose_one] using e
  have s : Q=Q.transpose := by
    calc
      Q = Q*(M*Q.transpose) := by rw [qT,Matrix.mul_one]
      _ = Q.transpose := by rw [←Matrix.mul_assoc,qm,Matrix.one_mul]
  refine ⟨fun i j=>congrArg (fun P : Matrix Ix3 Ix3 ℝ=>P i j) s,?_⟩
  intro v V
  let z : SpaceModel := WithLp.toLp 2 (Q.mulVec (fun j=>v j))
  have Mz : M.mulVec (fun j=>z j)=(fun j=>v j) := by
    change M.mulVec (Q.mulVec (fun j=>v j))=_
    rw [Matrix.mulVec_mulVec,mq,Matrix.one_mulVec]
  have zn : z≠0 := by
    intro Z
    have E : v=0 := by
      apply PiLp.ext
      intro i
      have J := congrFun Mz i
      rw [Z] at J
      change (M *ᵥ (0 : Ix3→ℝ)) i=v i at J
      rw [Matrix.mulVec_zero,Pi.zero_apply] at J
      exact J.symm
    exact V E
  have A : (∑ i : Ix3,∑ j : Ix3,Q i j*v j*v i)=(∑ i : Ix3,z i*v i) := by
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [←Finset.sum_mul]
    rfl
  have B : (∑ i : Ix3,∑ j : Ix3,M i j*z j*z i)=(∑ i : Ix3,v i*z i) := by
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [←Finset.sum_mul]
    exact congrArg (fun x=>x*z i) (congrFun Mz i)
  change 0<(∑ i : Ix3,∑ j : Ix3,Q i j*v j*v i)
  rw [A,show (∑ i : Ix3,z i*v i)=(∑ i : Ix3,v i*z i) from Finset.sum_congr rfl (fun i _=>mul_comm _ _),←B]
  exact H z zn

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_induced_inverse_symmetric_positive
