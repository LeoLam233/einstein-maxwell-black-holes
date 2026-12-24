import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import integration_tod3.StationaryHodgeConformal

/-! The general positive-oriented Hodge covariance is here
specialized to the exact rank-one A written in Proposition 5.
It is applied to a pointwise tangent linear map, not to a
diffeomorphism of the stationary chart. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def rankPullCov (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ) (F : Cov2) : Cov2 :=
  fun x=> (actualRankA (T x) (w x) (D x)).transpose*F x*actualRankA (T x) (w x) (D x)

def transformedPhysicalMetric (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ) (g : Cov2) : Cov2 :=
  fun x=>actualRankMetric (g x) (T x) (w x) (D x)

theorem actual_rank_pull_Hodge (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g F : Cov2) (x : SpaceTimeModel) (hD : 0<D x)
    (hW : (∑ i,T x i*w x i)=1-D x)
    (hg : (g x).det<0) :
    hodgeTwo (transformedPhysicalMetric T w D g) (rankPullCov T w D F) x =
      (actualRankA (T x) (w x) (D x)).transpose*hodgeTwo g F x*
        actualRankA (T x) (w x) (D x) := by
  let A := actualRankA (T x) (w x) (D x)
  let g₀ := rankPullCov T w D g
  let F₀ := rankPullCov T w D F
  have ha : A.det=1/D x := actual_rank_det (T x) (w x) (D x) hD.ne' hW
  have hap : 0<A.det := by rw [ha]; exact one_div_pos.mpr hD
  have hg₀ : (g₀ x).det<0 := by
    change (A.transpose*g x*A).det<0
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hap hg) hap
  have hx : Tod4.physicalPointDual (g₀ x) (F₀ x) 1 =
      A.transpose*Tod4.physicalPointDual (g x) (F x) 1*A :=
    Tod4.physicalPointDual_covariant (g x) (g₀ x) (F x) (F₀ x) A 1 1
      (Or.inl rfl) (Or.inl rfl) hg hg₀ rfl rfl (by simpa only [one_mul] using hap)
  have h₁ : Tod4.physicalPointDual (g₀ x) (F₀ x) 1=hodgeTwo g₀ F₀ x := by
    ext i j
    rw [Tod4.physicalPointDual_eq_coord g₀ F₀ x,one_mul]
  have h₀ : Tod4.physicalPointDual (g x) (F x) 1=hodgeTwo g F x := by
    ext i j
    rw [Tod4.physicalPointDual_eq_coord g F x,one_mul]
  rw [h₀,h₁] at hx
  change hodgeTwo (conformalMetric D g₀) F₀ x=A.transpose*hodgeTwo g F x*A
  rw [actual_Hodge_conformal D g₀ F₀ x hD.ne' (isUnit_iff_ne_zero.mpr hg₀.ne)]
  exact hx

#print axioms actual_rank_pull_Hodge
end
end EMClassification.Tod3.StationaryTransform

