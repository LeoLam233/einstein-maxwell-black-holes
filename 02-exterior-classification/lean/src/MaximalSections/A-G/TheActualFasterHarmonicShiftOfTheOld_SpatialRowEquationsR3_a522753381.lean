import C30RTod5TheActualHarmonicMixedCovariantRowAndItsOwnSpatialBlockPayTheFasterInverseShiftWithoutChangingTheOldKillingTime

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The nearly Euclidean original spatial block pays the uniform
constant in the true inverse mixed rate. This only uses the three
actual spatial row equations; no separate asymptotic inverse series
or additional chart is chosen. -/
theorem c30rTod5_the_nearly_euclidean_original_spatial_block_preserves_the_faster_mixed_row_rate_in_the_true_inverse
    (G:Matrix Ix4 Ix4 ℝ)(gu:IsUnit G.det)
    (T B f:ℝ)(bp:0≤B)(fp:0≤f)
    (a:∀i j:Ix3,|G i.succ j.succ-(if i=j then 1 else 0)|≤(1/6:ℝ))
    (time:|(G⁻¹) 0 0|≤T)
    (shift:∀i:Ix3,|G i.succ 0|≤B*f):
    ∀i:Ix3,|(G⁻¹) i.succ 0|≤(6*T*B)*f:=by
  let q:Ix3→ℝ:=fun i=>(G⁻¹) i.succ 0
  let p:Ix3→ℝ:=fun i=>G i.succ 0
  let c:ℝ:=-(G⁻¹) 0 0
  let S:=∑i:Ix3,|q i|
  have row(i:Ix3):(∑j:Ix3,G i.succ j.succ*q j)=c*p i:=by
    have h:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i.succ 0) (Matrix.mul_nonsing_inv G gu)
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,if_neg (Fin.succ_ne_zero i)] at h
    change (∑j:Ix3,G i.succ j.succ*(G⁻¹) j.succ 0)=-(G⁻¹) 0 0*G i.succ 0
    rw [neg_mul,mul_comm ((G⁻¹) 0 0) (G i.succ 0)]
    exact eq_neg_of_add_eq_zero_right h
  let D(i j:Ix3):ℝ:=G i.succ j.succ-(if i=j then 1 else 0)
  have E(i:Ix3):q i=c*p i-∑j:Ix3,D i j*q j:=by
    rw [←row i,←Finset.sum_sub_distrib]
    have eq:(∑j:Ix3,(G i.succ j.succ*q j-D i j*q j))=∑j:Ix3,(if i=j then 1 else 0)*q j:=by
      apply Finset.sum_congr rfl
      intro j _
      unfold D
      ring
    rw [eq]
    simp [ite_mul,Finset.sum_ite_eq']
  have bound(i:Ix3):|q i|≤T*(B*f)+(1/6:ℝ)*S:=by
    rw [E]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,show |c|=|(G⁻¹) 0 0| from abs_neg _]
      exact mul_le_mul time (shift i) (abs_nonneg _) ((abs_nonneg _).trans time)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _≤∑j:Ix3,(1/6:ℝ)*|q j|:=
          Finset.sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_right (a i j) (abs_nonneg _))
        _=_:=by simp only [S,Finset.mul_sum]
  have total:S≤3*(T*(B*f)+(1/6:ℝ)*S):=by
    change (∑i:Ix3,|q i|)≤_
    exact (Finset.sum_le_sum (fun i _=>bound i)).trans_eq (by simp <;> ring)
  have F:S≤(6*T*B)*f:=by linarith only [total]
  intro i
  exact (Finset.single_le_sum (fun j _=>abs_nonneg (q j)) (Finset.mem_univ i)).trans F

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_nearly_euclidean_original_spatial_block_preserves_the_faster_mixed_row_rate_in_the_true_inverse
