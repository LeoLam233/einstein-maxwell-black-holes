import TOD4_HORIZONTAL_SHARP_ACTUAL_MAXIMAL_FLUX_R4
import TOD4_HORIZONTAL_SHARP_ACTUAL_LORENTZ_FRAME_R3
import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2

/-! Exact lapse scaling for the original vertex of the prescribed
horizontal family: no auxiliary metric norm or independent lapse
is added. The same actual g#, original g, and registered g′ enter. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform Matrix
open scoped Matrix BigOperators
noncomputable section

theorem horizontalSharp_spacelike_is_original
    (g : R4) (T u : V4) (ell A : ℝ) (hA : 0<A)
    (hl : 0≤ell) (hl' : ell≤1) (hf : sharpNorm g T<1)
    (hU : 0<frameTwoEval (horizontalSharpMetric g T ell A) u u) :
    0<frameTwoEval g u u := by
  have hC := (sharp_parameters_positive ell _ hl hl' hf).2
  have hSub : 0≤(sharpC ell (sharpNorm g T)/(sharpQ ell (sharpNorm g T))^2)*(u ⬝ᵥ (g *ᵥ T))^2 :=
    mul_nonneg (div_nonneg hC (sq_nonneg _)) (sq_nonneg _)
  have hB := horizontalSharp_base_directional_square g T u ell
  have hA' : frameTwoEval (horizontalSharpMetric g T ell A) u u=
      A*frameTwoEval (horizontalSharpBase g T ell) u u := by
    unfold horizontalSharpMetric frameTwoEval
    rw [Matrix.smul_mulVec,dotProduct_smul]
    rfl
  rw [hA'] at hU
  have hPos := (mul_pos_iff_of_pos_left hA).mp hU
  linarith only [hPos,hB,hSub]

theorem horizontalSharp_base_energy_stationary (g : R4) (T : V4) (ell D : ℝ)
    (hq : sharpQ ell (sharpNorm g T)≠0) :
    frameTwoEval (horizontalSharpMetric g T ell D) T T =
       D/(sharpQ ell (sharpNorm g T))^2 * frameTwoEval g T T := by
  unfold horizontalSharpMetric frameTwoEval
  rw [Matrix.smul_mulVec,horizontalSharp_base_stationary_covector g T ell hq,
    smul_smul,dotProduct_smul]
  rfl

theorem horizontalSharp_registered_rank_time (g : R4) (T w : V4) (D a : ℝ)
    (hD : D≠0) (hw : (∑ i : Ix4,w i*T i)=1-D) :
    let A := actualRankA T w D
    frameTwoEval (D • (A.transpose*g*A)) (a • T) (a • T) =
      (a^2/D)*frameTwoEval g T T := by
  let A := actualRankA T w D
  have hT : A *ᵥ T=D⁻¹ • T := by
    change actualRankA T w D *ᵥ T=D⁻¹ • T
    rw [actualHorizontalRank_mulVec,hw]
    ext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring
  have hTa : A *ᵥ (a • T)=(a/D) • T := by
    rw [Matrix.mulVec_smul,hT,smul_smul,div_eq_mul_inv]
  change frameTwoEval (D • (A.transpose*g*A)) (a • T) (a • T)=_
  have hScale (M : R4) (u v : V4) : frameTwoEval (D • M) u v = D*frameTwoEval M u v := by
    unfold frameTwoEval
    rw [Matrix.smul_mulVec,dotProduct_smul]
    rfl
  rw [hScale,frameTwoEval_pull,hTa,frameTwoEval_smul_left,frameTwoEval_smul_right]
  field_simp

theorem horizontalSharp_same_lapse_from_stationary_norms
    (D q a N N_b normY normT X2 Xb2 : ℝ)
    (hD : 0<D) (hq : 0<q) (ha : 0<a) (hN : 0<N) (hNb : 0<N_b)
    (hY : normY=X2-N^2) (hT : normT=Xb2-N_b^2)
    (hf : (D/q/a)^2*normY=normT) (hXb : Xb2=(D/q/a)^2*X2) :
    N_b=(D/q/a)*N := by
  have hp : 0<D/q/a*N := mul_pos (div_pos (div_pos hD hq) ha) hN
  have hs : N_b^2=((D/q/a)*N)^2 := by
    rw [hY,hT,hXb] at hf
    linear_combination hf
  have hFact : (N_b-D/q/a*N)*(N_b+D/q/a*N)=0 := by linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right (add_pos hNb hp).ne')

theorem horizontalSharp_physical_lapse_exact
    (g : R4) (T w : V4) (D a ell N N_b X2 Xb2 : ℝ)
    (hD : 0<D) (ha : 0<a) (hN : 0<N) (hNb : 0<N_b)
    (hq : 0<sharpQ ell (sharpNorm g T))
    (hw : (∑ i : Ix4,w i*T i)=1-D)
    (hY : frameTwoEval (D • ((actualRankA T w D).transpose*g*actualRankA T w D))
      (a • T) (a • T)=X2-N^2)
    (hT : frameTwoEval (horizontalSharpMetric g T ell D) T T=Xb2-N_b^2)
    (hX : Xb2=(D/(sharpQ ell (sharpNorm g T))/a)^2*X2) :
    N_b=(D/(sharpQ ell (sharpNorm g T))/a)*N := by
  have A := horizontalSharp_registered_rank_time g T w D a hD.ne' hw
  have B := horizontalSharp_base_energy_stationary g T ell D hq.ne'
  refine horizontalSharp_same_lapse_from_stationary_norms D _ a N N_b _ _ X2 Xb2
    hD hq ha hN hNb hY hT ?_ hX
  rw [A,B]
  field_simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalSharp_spacelike_is_original
#print axioms EMClassification.Tod4.horizontalSharp_base_energy_stationary
#print axioms EMClassification.Tod4.horizontalSharp_registered_rank_time
#print axioms EMClassification.Tod4.horizontalSharp_physical_lapse_exact
