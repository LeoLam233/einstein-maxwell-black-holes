import EINSTEIN_MAXWELL
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! C30R L3021–3038. Exact real rank-one stationary map and metric.
The determinant is positive and the inverse exists also at f=0. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section
abbrev R4 := Matrix Ix4 Ix4 ℝ
abbrev V4 := Ix4→ℝ

def rankTerm (u v : V4) : R4 := Matrix.replicateCol PUnit.{1} u*Matrix.replicateRow PUnit.{1} v
def actualRankA (T w : V4) (D : ℝ) : R4 := 1+rankTerm T (fun i=>w i/D)
def actualRankB (T w : V4) : R4 := 1-rankTerm T w
def actualRankMetric (g : R4) (T w : V4) (D : ℝ) : R4 :=
  D • ((actualRankA T w D).transpose*g*actualRankA T w D)

theorem rankTerm_slot (u v : V4) (i j : Ix4) : rankTerm u v i j=u i*v j := by
  simp [rankTerm,Matrix.mul_apply]

theorem actual_rank_det (T w : V4) (D : ℝ) (D0 : D≠0)
    (hn : (∑ i,T i*w i)=1-D) : (actualRankA T w D).det=1/D := by
  unfold actualRankA rankTerm
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hd : (fun i=>w i/D) ⬝ᵥ T = (1-D)/D := by
    change (∑ i,w i/D*T i)=(1-D)/D
    rw [←hn,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hd]
  field_simp
  ring

theorem rankTerm_comp (u v p q : V4) (i j : Ix4) :
    (rankTerm u v*rankTerm p q) i j = u i*q j*(∑ k,v k*p k) := by
  simp only [Matrix.mul_apply,rankTerm_slot,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  ring

theorem actual_rank_right_inverse (T w : V4) (D : ℝ) (D0 : D≠0)
    (hn : (∑ i,T i*w i)=1-D) : actualRankA T w D * actualRankB T w=1 := by
  unfold actualRankA actualRankB
  rw [add_mul,one_mul,mul_sub,mul_one]
  ext i j
  change (1 : R4) i j-rankTerm T w i j+
    (rankTerm T (fun z=>w z/D) i j-(rankTerm T (fun z=>w z/D)*rankTerm T w) i j)=(1:R4) i j
  have hr : (∑ k,w k/D*T k)=(1-D)/D := by
    rw [←hn,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [rankTerm_comp,hr]
  simp only [rankTerm_slot]
  field_simp
  ring

theorem actual_rank_left_inverse (T w : V4) (D : ℝ) (D0 : D≠0)
    (hn : (∑ i,T i*w i)=1-D) : actualRankB T w * actualRankA T w D=1 := by
  unfold actualRankA actualRankB
  rw [mul_add,mul_one,sub_mul,one_mul]
  ext i j
  change (1 : R4) i j-rankTerm T w i j+
    (rankTerm T (fun z=>w z/D) i j-(rankTerm T w*rankTerm T (fun z=>w z/D)) i j)=(1:R4) i j
  have hr : (∑ k,w k*T k)=1-D := by simpa only [mul_comm] using hn
  rw [rankTerm_comp,hr]
  simp only [rankTerm_slot]
  field_simp
  ring

theorem actual_rank_inverse (T w : V4) (D : ℝ) (D0 : D≠0)
    (hn : (∑ i,T i*w i)=1-D) :
    (actualRankA T w D)⁻¹=actualRankB T w := by
  exact Matrix.inv_eq_right_inv (actual_rank_right_inverse T w D D0 hn)

theorem actual_rank_metric_det (g : R4) (T w : V4) (D : ℝ) (D0 : D≠0)
    (hn : (∑ i,T i*w i)=1-D) :
    (actualRankMetric g T w D).det=D^2*g.det := by
  unfold actualRankMetric
  rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,actual_rank_det T w D D0 hn]
  norm_num [Fintype.card_fin]
  field_simp

theorem actual_rank_metric_volume (g : R4) (T w : V4) (D : ℝ) (Dpos : 0<D)
    (hn : (∑ i,T i*w i)=1-D) :
    Real.sqrt (-(actualRankMetric g T w D).det)=D*Real.sqrt (-g.det) := by
  rw [actual_rank_metric_det g T w D (ne_of_gt Dpos) hn,←mul_neg,
    Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq Dpos.le]

#print axioms rankTerm_slot
#print axioms actual_rank_det
#print axioms actual_rank_right_inverse
#print axioms actual_rank_left_inverse
#print axioms actual_rank_inverse
#print axioms actual_rank_metric_volume
end
end EMClassification.Tod3.StationaryTransform

