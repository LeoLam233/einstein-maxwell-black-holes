import integration_tod3.RestActualTwistFarPhysicalRate

open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- Exact all-order-ready splitting of the very same original raised
spatial slots. Every nonspatial contribution to the time Hodge has
at least one true inverse Minkowski defect factor. -/
theorem actualOuter_same_raised_spatial_twist_exact_flat_plus_one_inverse_defect
    (g B : Cov2) (z : SpaceTimeModel) (i j : Ix3) :
    let Q := (g z)⁻¹
    let F := originalRestFlatMetric
    let D := Q-F
    raiseTwo g B z i.succ j.succ=
      B z i.succ j.succ+((D*B z*Q.transpose)+(F*B z*D.transpose)) i.succ j.succ := by
  intro Q F D
  have H : Q*B z*Q.transpose-F*B z*F.transpose=
      D*B z*Q.transpose+F*B z*D.transpose := by
    dsimp only [D]
    rw [Matrix.transpose_sub,mul_sub,sub_mul,sub_mul]
    abel
  have R := congrArg (fun W : Matrix Ix4 Ix4 ℝ=>W i.succ j.succ) H
  change (Q*B z*Q.transpose) i.succ j.succ-(F*B z*F.transpose) i.succ j.succ=_ at R
  rw [show (F*B z*F.transpose) i.succ j.succ=B z i.succ j.succ from
    rest_flat_raised_spatial_same_slot (B z) i j] at R
  rw [raiseTwo_matrix_product]
  change (Q*B z*Q.transpose) i.succ j.succ=_
  linarith only [R]

def actualOuterTwistCyclicPair : Ix3→Ix3×Ix3 :=
  fun i=>if i=0 then (1,2) else if i=1 then (2,0) else (0,1)

/-- This is the true corrected Killing twist differential on the
same native field, now split before taking any high derivatives. -/
theorem actualOuter_same_native_corrected_twist_differential_has_exact_weighted_split
    (g : Cov2) (a b : SpaceTimeModel→ℝ) (σ : ℝ) (z : SpaceTimeModel) (i : Ix3) :
    let B := restWrittenTimeExterior g
    let Q := (g z)⁻¹
    let F := originalRestFlatMetric
    let D := Q-F
    let q := actualOuterTwistCyclicPair i
    let ρ := Real.sqrt (-(g z).det)
    restActualWrittenCorrectedTwist g a b σ z i.succ=
      σ*ρ*(B z q.1.succ q.2.succ+((D*B z*Q.transpose)+(F*B z*D.transpose)) q.1.succ q.2.succ)-
      2*(a z*chartPartial b z i.succ-b z*chartPartial a z i.succ) := by
  intro B Q F D q ρ
  have sk (k l : Ix4) : B z k l= -B z l k := by
    dsimp only [B,restWrittenTimeExterior]
    ring
  have S : hodgeTwo g B z 0 i.succ=ρ*raiseTwo g B z q.1.succ q.2.succ := by
    obtain ⟨A₀,A₁,A₂⟩ := rest_actual_Hodge_cyclic_time_slots g B z sk
    fin_cases i
    · simpa [q,actualOuterTwistCyclicPair] using A₀
    · simpa [q,actualOuterTwistCyclicPair] using A₁
    · simpa [q,actualOuterTwistCyclicPair] using A₂
  have E := actualOuter_same_raised_spatial_twist_exact_flat_plus_one_inverse_defect g B z q.1 q.2
  unfold restActualWrittenCorrectedTwist
  change σ*hodgeTwo g B z 0 i.succ-2*(a z*chartPartial b z i.succ-b z*chartPartial a z i.succ)=_
  rw [S,E]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_raised_spatial_twist_exact_flat_plus_one_inverse_defect
#print axioms EMClassification.Tod4.actualOuter_same_native_corrected_twist_differential_has_exact_weighted_split
