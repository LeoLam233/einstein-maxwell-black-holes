import integration_tod3.StationaryActualRawStressAngle
import integration_tod3.StationaryResidualAngle
import integration_tod3.StationaryActualFlowboxRicci

/-! The C30R Einstein residual transport from the actual Ricci
and Maxwell angular derivatives. The derivative of the residual
is symmetric by its rank formula. Starting at zero consequently
recovers its symmetry on the angle interval, so no separate
coordinate-curvature symmetry theorem is imposed as a premise. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped BigOperators Topology Polynomial
open StationaryRicci (stationTime)
noncomputable section

def rankSymmetricReply (V : V4) (R : R4) : R4 :=
  Matrix.of (fun b c=>R b 0*V c+R c 0*V b)

theorem rankSymmetricReply_swap (V : V4) (R : R4) (b c : Ix) :
    rankSymmetricReply V R b c=rankSymmetricReply V R c b := by
  simp only [rankSymmetricReply,Matrix.of_apply,add_comm]

theorem rankSymmetricReply_sub (V : V4) (R S : R4) :
    rankSymmetricReply V (R-S)=rankSymmetricReply V R-rankSymmetricReply V S := by
  ext b c
  simp only [rankSymmetricReply,Matrix.of_apply,Matrix.sub_apply]
  ring

theorem actual_stationary_rank_covariant_reply (V : V4) (R : R4)
    (hR : ∀ b c,R b c=R c b) :
    (rankTerm stationTime V).transpose*R+R*rankTerm stationTime V=rankSymmetricReply V R := by
  ext b c
  simp only [rankSymmetricReply,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,rankTerm_slot]
  have E₁ : (∑ i,stationTime i*V b*R i c)=V b*R 0 c := by
    simp [stationTime,ite_mul]
  have E₂ : (∑ i,R b i*(stationTime i*V c))=R b 0*V c := by
    simp [stationTime,ite_mul,mul_ite]
  rw [E₁,E₂,hR 0 c]
  ring

theorem actual_real_sourcePair_self_symmetric (G : R4) (P : Two) (hG : G.transpose=G) :
    (sourcePairMatrix G P P).transpose=sourcePairMatrix G P P := by
  unfold sourcePairMatrix
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hG]
  simp only [mul_assoc]

theorem actual_two_field_source_symmetric (G : R4) (P Q : Two) (hG : G.transpose=G) :
    (actualTwoFieldSource G P Q).transpose=actualTwoFieldSource G P Q := by
  simp only [actualTwoFieldSource,Matrix.transpose_add,actual_real_sourcePair_self_symmetric _ _ hG]

theorem actual_join_Ricci_and_Maxwell_residual
    (Ric S : ℝ→R4) (V : V4) (E : R4) (θ : ℝ)
    (hSymS : (S θ).transpose=S θ)
    (hRic : MatrixAngleDeriv Ric (rankSymmetricReply V (Ric θ)+E) θ)
    (hStress : MatrixAngleDeriv S
      ((rankTerm stationTime V).transpose*S θ+S θ*rankTerm stationTime V+E) θ) :
    MatrixAngleDeriv (fun t=>Ric t-S t) (rankSymmetricReply V (Ric θ-S θ)) θ := by
  have hSym (i j : Ix) : S θ i j=S θ j i :=
    congrArg (fun M : R4=>M j i) hSymS
  rw [actual_stationary_rank_covariant_reply V (S θ) hSym] at hStress
  intro i j
  have H := (hRic i j).sub (hStress i j)
  rw [rankSymmetricReply_sub]
  have e : (rankSymmetricReply V (Ric θ)+E) i j-(rankSymmetricReply V (S θ)+E) i j=
      (rankSymmetricReply V (Ric θ)-rankSymmetricReply V (S θ)) i j := by
    simp only [Matrix.sub_apply,Matrix.add_apply]
    ring
  rw [e] at H
  exact H

theorem actual_rank_angle_zero_symmetry
    (R : ℝ→R4) (V : ℝ→V4) (ε : ℝ) (hε : 0<ε)
    (hR : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv R (rankSymmetricReply (V t) (R t)) t)
    (h0 : R 0=0) :
    ∀ t∈Ioo (-ε) ε,∀ b c,R t b c=R t c b := by
  let U := Ioo (-ε) ε
  have hU : IsOpen U := isOpen_Ioo
  have h0u : (0:ℝ)∈U := ⟨neg_lt_zero.mpr hε,hε⟩
  intro t ht b c
  let f : ℝ→ℝ := fun t=>R t b c-R t c b
  have hf (t : ℝ) (ht : t∈U) : HasDerivAt f 0 t := by
    have h := (hR t ht b c).sub (hR t ht c b)
    rwa [rankSymmetricReply_swap (V t) (R t) b c,sub_self] at h
  have diff : DifferentiableOn ℝ f U := fun t ht=>(hf t ht).differentiableAt.differentiableWithinAt
  have zero : U.EqOn (deriv f) 0 := fun t ht=>(hf t ht).deriv
  have H := hU.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected diff zero ht h0u
  change R t b c-R t c b=R 0 b c-R 0 c b at H
  rw [h0,Matrix.zero_apply,Matrix.zero_apply,sub_self] at H
  exact sub_eq_zero.mp H

theorem actual_rank_angle_residual_all_regular
    (A B R : ℝ→R4) (V : ℝ→V4) (ε : ℝ) (hε : 0<ε)
    (inv : ∀ t∈Ioo (-ε) ε,B t*A t=1)
    (hB : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv B (-(rankTerm stationTime (V t)*B t)) t)
    (hR : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv R (rankSymmetricReply (V t) (R t)) t)
    (h0 : R 0=0) (D : ℝ[X]) (D0 : D.eval 1≠0)
    (Q : ℝ→R4) (rat : ∀ i j,OverPolynomial D (fun s=>Q s i j))
    (read : ∀ᶠ t in 𝓝 (0:ℝ),Q (Real.cos t)=R t) :
    ∀ s,D.eval s≠0→Q s=0 := by
  refine actual_stationary_residual_all_regular_parameters A B R (fun t=>rankTerm stationTime (V t))
    ε hε inv hB ?_ h0 D D0 Q rat read
  intro t ht
  rw [actual_stationary_rank_covariant_reply (V t) (R t) (actual_rank_angle_zero_symmetry R V ε hε hR h0 t ht)]
  exact hR t ht

#print axioms actual_stationary_rank_covariant_reply
#print axioms actual_join_Ricci_and_Maxwell_residual
#print axioms actual_rank_angle_zero_symmetry
#print axioms actual_rank_angle_residual_all_regular
end
end EMClassification.Tod3.StationaryTransform

