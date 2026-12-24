import C30RTod5TheTrueOriginalEndClockAutomaticallyMakesItsOwnAnnularSharpTensorTemporalR4
import C30RTod5TheSamePhysicalSharpRankIsNaturalUnderEveryActualFixedClockSpatialChangeR3

namespace EMClassification.Tod4
open Set Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-- The original sharp rank perturbation multiplies the entire
stationary column by the same scalar. Thus the fast covariant
mixed row of the original harmonic time implies the fast inverse
mixed row of the genuine sharp metric using only a compact inverse
spatial bound; the scalar itself need not be estimated separately. -/
theorem c30rTod5_a_true_stationary_rank_change_keeps_the_original_mixed_to_time_ratios_and_its_actual_inverse_mixed_decay
    (g:Matrix Ix4 Ix4 ℝ)(s a c U B m:ℝ)(cp:0<c)(Up:0≤U)(Bp:0≤B)(mp:0≤m)
    (gtime:c≤|g 0 0|)(mixed:∀j:Ix3,|g j.succ 0|≤B*m):
    let G:=horizontalSharpMetric g stationTime s a
    IsUnit G.det→G 0 0≠0→
    (∀i j:Ix3,|(G⁻¹) i.succ j.succ|≤U)→
    (∀i:Ix4,G i 0=g i 0/g 0 0*G 0 0) ∧
      ∀i:Ix3,|(G⁻¹) i.succ 0|≤(3*U*B/c)*m:=by
  intro G Gn T cap
  have v(i:Ix4):(g *ᵥ stationTime) i=g i 0:=by
    change (∑j:Ix4,g i j*stationTime j)=g i 0
    rw [Fin.sum_univ_succ]
    have one:stationTime 0=1:=by simp [stationTime]
    have zz(j:Ix3):stationTime j.succ=0:=by simp [stationTime]
    simp only [one,zz,mul_one,mul_zero,Finset.sum_const_zero,add_zero]
  let k:=sharpC s (sharpNorm g stationTime)/(sharpQ s (sharpNorm g stationTime))^2
  have col(i:Ix4):G i 0=a*(1-k*g 0 0)*g i 0:=by
    change a*(g i 0-k*rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime) i 0)=_
    rw [rankTerm_slot,v,v]
    ring
  have gt:g 0 0≠0:=abs_pos.mp (cp.trans_le gtime)
  have ratio(i:Ix4):G i 0=g i 0/g 0 0*G 0 0:=by
    rw [col i,col 0]
    field_simp [gt]
    <;> ring
  refine ⟨ratio,?_⟩
  intro i
  have E:(G⁻¹*G) i.succ 0=0:=by rw [Matrix.nonsing_inv_mul _ Gn];simp
  rw [Matrix.mul_apply,Fin.sum_univ_succ] at E
  have A:(G⁻¹) i.succ 0= -∑j:Ix3,(G⁻¹) i.succ j.succ*(g j.succ 0/g 0 0):=by
    have e := (show (∑j:Ix3,(G⁻¹) i.succ j.succ*G j.succ 0) =
        (∑j:Ix3,(G⁻¹) i.succ j.succ*(g j.succ 0/g 0 0))*G 0 0 by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [ratio j.succ,mul_assoc])
    rw [e,←add_mul,mul_eq_zero] at E
    linarith only [E.resolve_right T]
  have bound(j:Ix3):|g j.succ 0/g 0 0|≤B*m/c:=by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right (mixed j) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (mul_nonneg Bp mp) cp gtime)
  rw [A,abs_neg]
  calc
    |∑j:Ix3,(G⁻¹) i.succ j.succ*(g j.succ 0/g 0 0)|≤
        ∑j:Ix3,|(G⁻¹) i.succ j.succ*(g j.succ 0/g 0 0)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_:Ix3,U*(B*m/c):=by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (cap i j) (bound j) (abs_nonneg _) Up
    _=(3*U*B/c)*m:=by norm_num [Finset.sum_const] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_stationary_rank_change_keeps_the_original_mixed_to_time_ratios_and_its_actual_inverse_mixed_decay
