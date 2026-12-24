import TOD4_SCHAUDER_ACTUAL_HOLDER_CUTOFF_R3
import TOD2_NORM_WEIGHTED_HOLDER_GEOMETRIC_SOURCE_LIMIT

/-! The actual fixed-ball normalized source used in the weighted
Newton solve. Source and cutoff prices come before the receiving
point. No derivative of the original source is charged. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def normActualRestWeight (x:SpaceModel) : ℝ := 1+‖x‖
def normActualRestScale (x:SpaceModel) : ℝ := normActualRestWeight x/8

theorem norm_actual_rest_receiving_radius_pos (x:SpaceModel) :
    0<normActualRestScale x := by
  unfold normActualRestScale normActualRestWeight
  positivity

theorem norm_actual_rest_weight_same_scaled_ball (x u:SpaceModel) (U:‖u‖≤2) :
    normActualRestWeight x/2≤normActualRestWeight (x+normActualRestScale x • u) := by
  have P := (norm_actual_rest_receiving_radius_pos x).le
  have L : ‖x‖≤‖x+normActualRestScale x • u‖+normActualRestScale x*‖u‖ := by
    have H := norm_sub_le (x+normActualRestScale x • u) (normActualRestScale x • u)
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg P] at H
    exact H
  have K := mul_le_mul_of_nonneg_left U P
  unfold normActualRestScale normActualRestWeight at *
  linarith only [L,K,norm_nonneg x]

theorem norm_actual_rest_weight_inverse_half (x:SpaceModel) (p:ℝ) :
    (normActualRestWeight x/2)^(-p)=(2:ℝ)^p*normActualRestWeight x^(-p) := by
  have H : 0≤normActualRestWeight x := by unfold normActualRestWeight;positivity
  rw [Real.div_rpow H (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,mul_comm]

theorem norm_actual_rest_scaled_local_source_uniform
    (f χ:SpaceModel→ℝ) (α p A L:ℝ) (a:0≤α) (p0:0≤p) (A0:0≤A) (L0:0≤L)
    (F:normWeightedHolderSource (fun y=>normActualRestWeight y^(-p))
      (fun y z=>(min (normActualRestWeight y) (normActualRestWeight z))^(-p-α)*‖y-z‖^α) A f)
    (C:∀ y,|χ y|≤1) (H:∀ y z,|χ y-χ z|≤L*‖y-z‖^α)
    (S:∀ y,2<‖y‖→χ y=0) (x:SpaceModel) :
    actualNewtonScalarHolderBound α
      (((2:ℝ)^p+(2:ℝ)^(p+α)+L*(2:ℝ)^p)*A*normActualRestWeight x^(-p))
      (fun y=>χ y*f (x+normActualRestScale x • y)) := by
  let ρ := normActualRestWeight x
  let R := normActualRestScale x
  let V := fun y:SpaceModel=>x+R • y
  let U := closedBall (0:SpaceModel) 2
  have ρp : 0<ρ := by unfold ρ normActualRestWeight;positivity
  have Rp : 0<R := norm_actual_rest_receiving_radius_pos x
  have Rρ : R≤ρ := by change ρ/8≤ρ;linarith only [ρp]
  have rad (y:SpaceModel) (Y:y∈U) : ρ/2≤normActualRestWeight (V y) :=
    norm_actual_rest_weight_same_scaled_ball x y (by simpa only [U,mem_closedBall,dist_zero_right] using Y)
  let M := A*(2:ℝ)^p*ρ^(-p)
  let K := A*(2:ℝ)^(p+α)*ρ^(-p)
  have ub (y:SpaceModel) (Y:y∈U) : |f (V y)|≤M := by
    calc
      _≤A*normActualRestWeight (V y)^(-p) := F.1 _
      _≤A*(ρ/2)^(-p) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (rad y Y) (neg_nonpos.mpr p0)) A0
      _=M := by rw [norm_actual_rest_weight_inverse_half x p];unfold M ρ;ring
  have uh (y:SpaceModel) (Y:y∈U) (z:SpaceModel) (Z:z∈U) :
      |f (V y)-f (V z)|≤K*‖y-z‖^α := by
    have m : ρ/2≤min (normActualRestWeight (V y)) (normActualRestWeight (V z)) :=
      le_min (rad y Y) (rad z Z)
    have E : ‖V y-V z‖=R*‖y-z‖ := by
      rw [show V y-V z=R • (y-z) by unfold V;rw [smul_sub];abel,norm_smul,Real.norm_of_nonneg Rp.le]
    have E₁ := Real.rpow_le_rpow_of_nonpos (show 0<ρ/2 by positivity) m
      (show -p-α≤0 by linarith only [p0,a])
    have E₂ := Real.rpow_le_rpow Rp.le Rρ a
    calc
      _≤A*((min (normActualRestWeight (V y)) (normActualRestWeight (V z)))^(-p-α)*‖V y-V z‖^α) := by
        exact (F.2 (V y) (V z)).trans_eq (by ring)
      _≤A*((ρ/2)^(-p-α)*(ρ^α*‖y-z‖^α)) := by
        rw [E,Real.mul_rpow Rp.le (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul E₁ (mul_le_mul_of_nonneg_right E₂ (Real.rpow_nonneg (norm_nonneg _) _))
            (by positivity) (by positivity)) A0
      _=K*‖y-z‖^α := by
        rw [show -p-α= -(p+α) by ring]
        have T : (ρ/2)^(-(p+α))=(2:ℝ)^(p+α)*ρ^(-(p+α)) :=
          norm_actual_rest_weight_inverse_half x (p+α)
        rw [T]
        have J : ρ^(-(p+α))*ρ^α=ρ^(-p) := by
          rw [←Real.rpow_add ρp,show -(p+α)+α= -p by ring]
        rw [show A*((2:ℝ)^(p+α)*ρ^(-(p+α))*(ρ^α*‖y-z‖^α))=
          A*(2:ℝ)^(p+α)*(ρ^(-(p+α))*ρ^α)*‖y-z‖^α by ring,J]
  have D := actualGraph_cutoff_Holder_local_to_global U χ (f ∘ V) α 1 L M K zero_le_one
    L0 (by unfold M;positivity) (by unfold K;positivity)
    (fun y Y=>S y (lt_of_not_ge fun h=>Y (by simpa only [U,mem_closedBall,dist_zero_right] using h)))
    C H ub uh
  have Lk : 1*M+1*K+L*M=
      (((2:ℝ)^p+(2:ℝ)^(p+α)+L*(2:ℝ)^p)*A*normActualRestWeight x^(-p)) := by
    unfold M K ρ
    ring
  rw [Lk] at D
  exact D

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_weight_same_scaled_ball
#print axioms EMClassification.norm_actual_rest_scaled_local_source_uniform
