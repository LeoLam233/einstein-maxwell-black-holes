import integration_tod3.StationaryResidualTransport
import integration_tod3.StationaryActualRankConnectionGerm
import integration_tod3.StationaryKillingFlat
import integration_tod3.StationaryActualAngleResidualJoin

/-! The written stationary rank-one family provides its own
actual metric variation and inverse variation. The trace
normalization is differentiated from w(T)=1-D, not asserted
for an independent ζ or an independent inverse. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped BigOperators Topology
open StationaryRicci (stationTime)
noncomputable section

theorem actual_rank_normalization_deriv
    (T : V4) (w : ℝ→V4) (D : ℝ→ℝ) (θ dD : ℝ) (dw : V4)
    (hD : HasDerivAt D dD θ) (hW : ∀ i,HasDerivAt (fun t=>w t i) (dw i) θ)
    (normal : ∀ᶠ t in 𝓝 θ,(∑ i,T i*w t i)=1-D t) :
    (∑ i,T i*dw i)= -dD := by
  have h (i : Ix4) := (hW i).const_mul (T i)
  have H : HasDerivAt (fun t=>∑ i,T i*w t i) (∑ i,T i*dw i) θ :=
    HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ)=>h i)
  have H' := hD.const_sub 1
  have E : (fun t=>∑ i,T i*w t i)=ᶠ[𝓝 θ] (fun t=>1-D t) := normal
  exact H.unique (H'.congr_of_eventuallyEq E)

theorem actual_rank_B_angleDerivative
    (T : V4) (w : ℝ→V4) (D : ℝ→ℝ) (θ dD : ℝ) (dw : V4)
    (hD0 : D θ≠0) (hD : HasDerivAt D dD θ)
    (hW : ∀ i,HasDerivAt (fun t=>w t i) (dw i) θ)
    (normal : ∀ᶠ t in 𝓝 θ,(∑ i,T i*w t i)=1-D t) :
    MatrixAngleDeriv (fun t=>actualRankB T (w t))
      (-(rankTerm T (actualZeta (D θ) dD (w θ) dw)*actualRankB T (w θ))) θ := by
  let ζ := actualZeta (D θ) dD (w θ) dw
  have zT : (∑ i,T i*ζ i)= -(dD/D θ) := by
    have ht := actual_rank_generator_time T (w θ) dw (D θ) dD hD0 normal.self_of_nhds
      (actual_rank_normalization_deriv T w D θ dD dw hD hW normal)
    exact eq_neg_of_add_eq_zero_right ht
  have hM : rankTerm T ζ*actualRankB T (w θ)=rankTerm T dw := by
    unfold actualRankB
    rw [mul_sub,mul_one]
    ext i j
    rw [Matrix.sub_apply,rankTerm_comp]
    simp only [rankTerm_slot]
    have hZT : (∑ k,ζ k*T k)= -(dD/D θ) := by simpa only [mul_comm] using zT
    rw [hZT]
    unfold ζ actualZeta
    ring
  change MatrixAngleDeriv (fun t=>actualRankB T (w t))
    (-(rankTerm T ζ*actualRankB T (w θ))) θ
  rw [hM]
  intro i j
  have H := ((hW j).const_mul (T i)).const_sub ((1:R4) i j)
  simpa only [actualRankB,Matrix.sub_apply,Matrix.neg_apply,rankTerm_slot] using H

theorem actual_rank_metric_angleDerivative
    (g : R4) (T : V4) (w : ℝ→V4) (D : ℝ→ℝ) (θ dD : ℝ) (dw : V4)
    (hD0 : D θ≠0) (hD : HasDerivAt D dD θ)
    (hW : ∀ i,HasDerivAt (fun t=>w t i) (dw i) θ)
    (normal : (∑ i,T i*w θ i)=1-D θ) :
    MatrixAngleDeriv (fun t=>actualRankMetric g T (w t) (D t))
      ((rankTerm T (actualZeta (D θ) dD (w θ) dw)).transpose*actualRankMetric g T (w θ) (D θ)+
        actualRankMetric g T (w θ) (D θ)*rankTerm T (actualZeta (D θ) dD (w θ) dw)+
          (dD/D θ) • actualRankMetric g T (w θ) (D θ)) θ := by
  let A : ℝ→R4 := fun t=>actualRankA T (w t) (D t)
  let Ad := actualRankDot T (D θ) dD (w θ) dw
  let M := rankTerm T (actualZeta (D θ) dD (w θ) dw)
  let C : ℝ→R4 := fun t=>(A t).transpose*g*A t
  have hA : MatrixAngleDeriv A Ad θ := actual_rank_angleDiff T D w θ dD dw hD0 hD hW
  have hG : MatrixAngleDeriv (fun _=>g) 0 θ := by
    intro i j
    simpa only [Matrix.zero_apply] using hasDerivAt_const θ (g i j)
  have hd := actual_matrix_angle_mul (fun t=>(A t).transpose) (fun _=>g) Ad.transpose 0 θ
    (actual_matrix_angle_transpose A Ad θ hA) hG
  simp only [mul_zero,add_zero] at hd
  have hC := actual_matrix_angle_mul (fun t=>(A t).transpose*g) A (Ad.transpose*g) Ad θ hd hA
  have hJet : MatrixAngleDeriv (fun t=>actualRankMetric g T (w t) (D t))
      (metricFamilyJet g (A θ) Ad (D θ) dD) θ := by
    intro i j
    have H := hD.mul (hC i j)
    change HasDerivAt (fun t=>actualRankMetric g T (w t) (D t) i j) _ θ
    have eq : (fun t=>actualRankMetric g T (w t) (D t) i j)=(D*(fun t=>C t i j)) := by
      funext t
      rfl
    rw [eq]
    simpa only [metricFamilyJet,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using H
  have e := actual_comoving_metric g (A θ) M Ad (D θ) dD hD0
    (actual_rank_generator T (w θ) dw (D θ) dD hD0 normal)
  have hEq :
      metricFamilyJet g (A θ) Ad (D θ) dD =
        M.transpose*actualRankMetric g T (w θ) (D θ)+actualRankMetric g T (w θ) (D θ)*M+
          (dD/D θ) • actualRankMetric g T (w θ) (D θ) := by
    change metricFamilyJet g (A θ) Ad (D θ) dD-
      (M.transpose*actualRankMetric g T (w θ) (D θ)+actualRankMetric g T (w θ) (D θ)*M)=_ at e
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  rw [hEq] at hJet
  exact hJet

theorem actual_rank_covariant_metric_jet (g : R4) (ζ : V4)
    (hg : ∀ i j,g i j=g j i) (i j : Ix4) :
    ((rankTerm stationTime ζ).transpose*g+g*rankTerm stationTime ζ) i j =
      (g 0 i)*ζ j+(g 0 j)*ζ i := by
  rw [actual_stationary_rank_covariant_reply ζ g hg]
  change g i 0*ζ j+g j 0*ζ i=_
  rw [hg i 0,hg j 0]

#print axioms actual_rank_normalization_deriv
#print axioms actual_rank_B_angleDerivative
#print axioms actual_rank_metric_angleDerivative
#print axioms actual_rank_covariant_metric_jet
end
end EMClassification.Tod3.StationaryTransform

