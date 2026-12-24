import integration_tod3.StationaryRankMetric

/-! In four dimensions the actual two-form Hodge operator is
unchanged by positive conformal multiplication. The scale can vary
over the same spacetime chart; no derivative of it enters this step. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def conformalMetric (D : SpaceTimeModel→ℝ) (g : Cov2) : Cov2 := fun x=>D x • g x

theorem actual_conformal_inverse (g : R4) (D : ℝ) (D0 : D≠0) (hg : IsUnit g.det) :
    (D • g)⁻¹=D⁻¹ • g⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ D0,one_smul,
    Matrix.mul_nonsing_inv _ hg]

theorem actual_conformalVolume_four (g : R4) (D : ℝ) :
    Real.sqrt (-(D • g).det)=D^2*Real.sqrt (-g.det) := by
  rw [Matrix.det_smul]
  norm_num [Fintype.card_fin]
  have hn : -(D^4*g.det)=(D^2)^2*(-g.det) := by ring
  rw [hn,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg D)]

theorem actual_conformalRaisedTwo
    (D : SpaceTimeModel→ℝ) (g F : Cov2) (x : SpaceTimeModel)
    (D0 : D x≠0) (hg : IsUnit (g x).det) (i j : Ix4) :
    raiseTwo (conformalMetric D g) F x i j=(D x)⁻¹*(D x)⁻¹*raiseTwo g F x i j := by
  unfold raiseTwo conformalMetric
  simp only [actual_conformal_inverse (g x) (D x) D0 hg,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem actual_Hodge_conformal (D : SpaceTimeModel→ℝ) (g F : Cov2) (x : SpaceTimeModel)
    (D0 : D x≠0) (hg : IsUnit (g x).det) :
    hodgeTwo (conformalMetric D g) F x=hodgeTwo g F x := by
  ext i j
  unfold hodgeTwo
  have hv : Real.sqrt (-(conformalMetric D g x).det)=
      (D x)^2*Real.sqrt (-(g x).det) := actual_conformalVolume_four _ _
  rw [hv]
  have hs : (∑ a,∑ b,leviCivita i j a b*raiseTwo (conformalMetric D g) F x a b)=
      (D x)⁻¹*(D x)⁻¹*(∑ a,∑ b,leviCivita i j a b*raiseTwo g F x a b) := by
    simp only [actual_conformalRaisedTwo D g F x D0 hg,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hs]
  field_simp

#print axioms actual_conformal_inverse
#print axioms actual_conformalVolume_four
#print axioms actual_conformalRaisedTwo
#print axioms actual_Hodge_conformal
end
end EMClassification.Tod3.StationaryTransform

