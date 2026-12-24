import TOD4_GRAPH_ACTUAL_ANGLE_PAIR_DERIVATIVES_R2
import TOD4_WEIGHTED_ANGLE_R4
import integration_tod3.PairedFluxTracefree

/-! The first derivative in C30R's weighted angle estimate,
in the same actual graph frame. The gain 2/3 is the true
trace-free contraction of K, not a loss from summing coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualWrittenGraphAngle (G : Cov2) (j n V : SpaceModel→SpaceTimeModel) : SpaceModel→ℝ :=
  fun x=> -graphWrittenPair G j n V x

theorem actualGraph_angle_first_from_same_frame
    (G : Cov2) (j n V : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (z : Ix3→SpaceModel) (K : M3) (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hn : DifferentiableAt ℝ n x) (hV : DifferentiableAt ℝ V x)
    (hW : ∀ i,normCutPullNabla G j n x (z i) =
      ∑ l : Ix3,K i l • fderiv ℝ j x (z l)) :
    let g := chartB G (j x)
    let W := fun l : Ix3=>g (fderiv ℝ j x (z l)) (V x)
    let E := fun i : Ix3=>-g (n x) (normCutPullNabla G j V x (z i))
    ∀ i,fderiv ℝ (actualWrittenGraphAngle G j n V) x (z i) = -(matrixAt K W) i+E i := by
  let P := graphWrittenPair G j n V
  have hG : DifferentiableAt ℝ (chartB G ∘ j) x := M.B.differentiableAt (by decide) |>.comp x hj
  have hp : DifferentiableAt ℝ P x := (hG.clm_apply hn).clm_apply hV
  have hNeg : fderiv ℝ (actualWrittenGraphAngle G j n V) x = -fderiv ℝ P x := hp.hasFDerivAt.neg.fderiv
  dsimp only
  intro i
  rw [hNeg,neg_apply,graphWrittenPair_actual_derivative G j n V x (z i) M hj hn hV,hW i]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,matrixAt,neg_add_rev,add_comm]

theorem actualGraph_angle_log_gradient_gain
    (K : M3) (W E Dv : V3) (v C : ℝ)
    (hv : 1≤v) (hSymm : ∀ i j,K i j=K j i) (hTr : K 0 0+K 1 1+K 2 2=0)
    (hW : sq3 W=v^2-1) (hE : sq3 E≤C^2*v^4)
    (hGrad : Dv= -(matrixAt K W)+E) :
    sq3 (v⁻¹ • Dv)≤(7/10)*matrixSq K+21*C^2*v^2 := by
  let A := matrixAt K W
  have H (i : Ix3) : (-A i+E i)^2≤(21/20)*(A i)^2+21*(E i)^2 := by
    nlinarith only [sq_nonneg (A i+20*E i)]
  have hA0 : sq3 A ≤ (2/3)*matrixSq K*sq3 W := source_tracefree_shift_norm K W hSymm hTr
  have hPos := matrixSq_nonneg K
  have hA : sq3 A ≤ (2/3)*matrixSq K*v^2 := by
    rw [hW, mul_sub, mul_one] at hA0
    have h := mul_nonneg (by norm_num : (0:ℝ)≤2/3) hPos
    linarith only [hA0,h]
  have hSum : sq3 Dv≤(21/20)*sq3 A+21*sq3 E := by
    rw [hGrad]
    change sq3 (-A+E)≤_
    simp only [sq3,dot3,Pi.neg_apply,Pi.add_apply]
    nlinarith only [H 0,H 1,H 2]
  have hGrad₀ : sq3 Dv ≤ ((7/10)*matrixSq K+21*C^2*v^2)*v^2 := by
    have ha := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤21/20)
    have he := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤21)
    linarith only [hSum,ha,he]
  rw [sq3_smul]
  have hz : v≠0 := (zero_lt_one.trans_le hv).ne'
  have hV : v⁻¹^2*v^2=1 := by rw [←mul_pow,inv_mul_cancel₀ hz,one_pow]
  have h := mul_le_mul_of_nonneg_left hGrad₀ (sq_nonneg v⁻¹)
  refine h.trans_eq ?_
  calc
    _ = (v⁻¹^2*v^2)*((7/10)*matrixSq K+21*C^2*v^2) := by ring
    _ = _ := by rw [hV,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_angle_first_from_same_frame
#print axioms EMClassification.Tod4.actualGraph_angle_log_gradient_gain