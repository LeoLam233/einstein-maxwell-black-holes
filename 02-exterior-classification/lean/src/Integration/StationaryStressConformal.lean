import integration_tod3.StationaryHodgeConformal
import Mathlib.Tactic.FieldSimp

/-! Physical Maxwell stress uses the same metric in both inverse
slots. Positive conformal scaling multiplies the actual stress by
D^{-1}; scaling either physical field by a multiplies its stress by
a². The latter is the exact removal of sqrt(1-s²) in the Ricci
residual, not an analytic continuation through a branch point. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actual_emStress_conformal
    (D : SpaceTimeModel→ℝ) (g F : Cov2) (x : SpaceTimeModel)
    (D0 : D x≠0) (hg : IsUnit (g x).det) (i j : Ix4) :
    emStress (conformalMetric D g) F x i j=(D x)⁻¹*emStress g F x i j := by
  have GI : ((conformalMetric D g x)⁻¹ : R4)= (D x)⁻¹ • (g x)⁻¹ :=
    actual_conformal_inverse (g x) (D x) D0 hg
  have a (u v : Ix4) : F x i u*((conformalMetric D g x)⁻¹) u v*F x j v =
      (D x)⁻¹*(F x i u*((g x)⁻¹) u v*F x j v) := by
    rw [GI,Matrix.smul_apply,smul_eq_mul]
    ring
  have b (u v : Ix4) :
      F x u v*raiseTwo (conformalMetric D g) F x u v =
      (D x)⁻¹*(D x)⁻¹*(F x u v*raiseTwo g F x u v) := by
    rw [actual_conformalRaisedTwo D g F x D0 hg]
    ring
  unfold emStress
  simp only [a,b,←Finset.mul_sum]
  simp only [conformalMetric,Matrix.smul_apply,smul_eq_mul]
  field_simp

def scaledPhysicalForm (q : ℝ) (F : Cov2) : Cov2 := fun x=>q • F x

theorem actual_raiseTwo_scale_field (g F : Cov2) (x : SpaceTimeModel)
    (q : ℝ) (i j : Ix4) :
    raiseTwo g (scaledPhysicalForm q F) x i j=q*raiseTwo g F x i j := by
  unfold raiseTwo scaledPhysicalForm
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  ring

theorem actual_emStress_scale_field (g F : Cov2) (x : SpaceTimeModel)
    (q : ℝ) (i j : Ix4) :
    emStress g (scaledPhysicalForm q F) x i j=q^2*emStress g F x i j := by
  have H1 (u v : Ix4) : scaledPhysicalForm q F x i u*((g x)⁻¹) u v*
      scaledPhysicalForm q F x j v=q^2*(F x i u*((g x)⁻¹) u v*F x j v) := by
    simp only [scaledPhysicalForm,Matrix.smul_apply,smul_eq_mul]
    ring
  have H2 (u v : Ix4) : scaledPhysicalForm q F x u v*
      raiseTwo g (scaledPhysicalForm q F) x u v=q^2*(F x u v*raiseTwo g F x u v) := by
    rw [actual_raiseTwo_scale_field]
    simp only [scaledPhysicalForm,Matrix.smul_apply,smul_eq_mul]
    ring
  unfold emStress
  simp only [H1,H2,←Finset.mul_sum]
  ring

theorem actual_emStress_square_root_rotation (g F : Cov2) (x : SpaceTimeModel)
    (s : ℝ) (h : 0≤1-s^2) (i j : Ix4) :
    emStress g (scaledPhysicalForm (Real.sqrt (1-s^2)) F) x i j=
      (1-s^2)*emStress g F x i j := by
  rw [actual_emStress_scale_field,Real.sq_sqrt h]

#print axioms actual_emStress_conformal
#print axioms actual_emStress_scale_field
#print axioms actual_emStress_square_root_rotation
end
end EMClassification.Tod3.StationaryTransform

