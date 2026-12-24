import TOD2_NORM_ACTUAL_PLANAR_TWIST_COEFFICIENT_R2

/-! Undo the same transverse Gram basis. This is the exact
C30R formula Omega=A*D+C(grad f-A*G)+f*ell, not a norm bound
in independently chosen variables. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4420
set_option maxHeartbeats 3100000

theorem norm_actual_planar_twist_rows_to_same_Omega
    (N β f D G : ℝ) (A df Ω db : Fin 2→ℝ) (M V : TransverseMatrix)
    (inverse : V*M=1)
    (hodge :
      M *ᵥ (Ω-D • A)=N⁻¹ • (normPhysicalPlanarQuarterTurn *ᵥ
        (β • (M *ᵥ (df-G • A))+f • db))) :
    Ω=D • A+normActualPlanarTwistC β N M V *ᵥ (df-G • A)+
      f • normActualPlanarTwistEll N V db := by
  let U := df-G • A
  have mul := congrArg (fun v:Fin 2→ℝ=>V *ᵥ v) hodge
  have L : V *ᵥ (M *ᵥ (Ω-D • A))=Ω-D • A := by
    rw [Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec]
  have rhs :
      V *ᵥ (N⁻¹ • (normPhysicalPlanarQuarterTurn *ᵥ (β • (M *ᵥ U)+f • db)))=
      normActualPlanarTwistC β N M V *ᵥ U+f • normActualPlanarTwistEll N V db := by
    unfold normActualPlanarTwistC normActualPlanarTwistEll
    simp only [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.smul_mulVec,smul_add,
      smul_smul,Matrix.mul_assoc]
    funext i
    simp [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [L] at mul
  change Ω-D • A=V *ᵥ (N⁻¹ • (normPhysicalPlanarQuarterTurn *ᵥ (β • (M *ᵥ U)+f • db))) at mul
  rw [rhs] at mul
  funext i
  have m := congrFun mul i
  change Ω i-D*A i=(normActualPlanarTwistC β N M V *ᵥ U) i+
    f*normActualPlanarTwistEll N V db i at m
  change Ω i=D*A i+(normActualPlanarTwistC β N M V *ᵥ U) i+
    f*normActualPlanarTwistEll N V db i
  linarith only [m]

end
end EMClassification
#print axioms EMClassification.norm_actual_planar_twist_rows_to_same_Omega
