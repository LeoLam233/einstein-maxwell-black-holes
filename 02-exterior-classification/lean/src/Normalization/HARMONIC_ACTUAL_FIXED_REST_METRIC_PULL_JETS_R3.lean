import TOD2_NORM_HARMONIC_ACTUAL_FIXED_LINEAR_ORDINARY_END_WORDS_R4
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_END_DET_R3

/-! Real constant covariant frame change, applied to the same
stationary metric. All three Cartesian orders retain one common
power weight in the new physical radius. -/
namespace EMClassification
open Set Filter Matrix
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

def normActualRestFixedMatrixPull (L:Matrix Ix4 Ix4 ℝ) (G:Matrix Ix4 Ix4 ℝ) : Matrix Ix4 Ix4 ℝ :=
  L.transpose*G*L

theorem norm_actual_rest_fixed_matrix_pull_exact_sum
    (L G:Matrix Ix4 Ix4 ℝ) (i j:Ix4) :
    normActualRestFixedMatrixPull L G i j=∑ab:Ix4×Ix4,(L ab.1 i*L ab.2 j)*G ab.1 ab.2 := by
  unfold normActualRestFixedMatrixPull
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

set_option maxHeartbeats 2200000 in
theorem norm_actual_original_fixed_rest_pull_weighted_two_jets
    (Q:E≃L[ℝ]E) (L:Matrix Ix4 Ix4 ℝ) (G:E→Matrix Ix4 Ix4 ℝ)
    (A:Matrix Ix4 Ix4 ℝ) (R β K:ℝ) (β0:0≤β) (K0:0≤K) (R1:1≤R)
    (H:∀x:E,R<‖x‖→∀i j:Ix4,NormWeightedCartesianJet
      (fun y=>G y i j) (A i j) x (K*‖x‖^(-β)) (K*‖x‖^(-1-β)) (K*‖x‖^(-2-β)))
    (i j:Ix4) :
    ∃B≥0,NormActualRelativeEndTwoJet
      (fun y=>normActualRestFixedMatrixPull L (G (Q y)) i j)
      (normActualRestFixedMatrixPull L A i j) {x:E|R<‖Q x‖} β B := by
  let e:=fun c:Ix4×Ix4=>|L c.1 i*L c.2 j|
  let C:=∑c:Ix4×Ix4,e c
  let l:=1+‖Q.symm.toContinuousLinearMap‖
  let v:=‖Q.toContinuousLinearMap‖
  let K₀:=C*K*l^β
  let K₁:=C*(3*v*K)*l^(1+β)
  let K₂:=C*(9*v^2*K)*l^(2+β)
  let Kf:=max K₀ (max K₁ K₂)
  have K₀0 : 0≤K₀ := by unfold K₀ C e l;positivity
  have Q0 : 0≤l := by unfold l;positivity
  have P (x:E) (X:R<‖Q x‖) (a:ℝ) (A0:0≤a) :
      ‖Q x‖^(-a)≤l^a*normHarmonicRadius x^(-a) :=
    norm_actual_fixed_inverse_linear_old_end_power_to_new_radius Q x a A0 (R1.trans X.le)
  refine ⟨Kf,K₀0.trans (le_max_left _ _),fun x X=>?_⟩
  have X' : R<‖Q x‖ := X
  let h:=fun c:Ix4×Ix4=>fun y:E=>(L c.1 i*L c.2 j)*G (Q y) c.1 c.2
  let ac:=fun c:Ix4×Ix4=>(L c.1 i*L c.2 j)*A c.1 c.2
  let w₀:=K*‖Q x‖^(-β)
  let w₁:=3*v*(K*‖Q x‖^(-1-β))
  let w₂:=9*v^2*(K*‖Q x‖^(-2-β))
  have V : ∀c∈(Finset.univ:Finset (Ix4×Ix4)),NormWeightedCartesianJet (h c) (ac c) x
      (e c*w₀) (e c*w₁) (e c*w₂) := by
    intro c _
    exact norm_weighted_cartesianJet_scale (L c.1 i*L c.2 j) (A c.1 c.2) (fun y=>G (Q y) c.1 c.2)
      x w₀ w₁ w₂ (norm_actual_fixed_linear_scalar_ordinary_weighted_jet Q.toContinuousLinearMap
        (fun y=>G y c.1 c.2) (A c.1 c.2) x _ _ _ (H _ X' c.1 c.2))
  have J := norm_weighted_cartesianJet_sum Finset.univ h ac x (fun c=>e c*w₀)
    (fun c=>e c*w₁) (fun c=>e c*w₂) V
  simp only [←Finset.sum_mul] at J
  have E1 : (fun y=>normActualRestFixedMatrixPull L (G (Q y)) i j)=(fun y=>∑c:Ix4×Ix4,h c y) :=
    funext (fun y=>norm_actual_rest_fixed_matrix_pull_exact_sum L (G (Q y)) i j)
  have E2 : normActualRestFixedMatrixPull L A i j=∑c:Ix4×Ix4,ac c :=
    norm_actual_rest_fixed_matrix_pull_exact_sum L A i j
  rw [E1,E2]
  refine norm_weighted_cartesianJet_mono _ _ _ _ _ _ _ _ _ J ?_ ?_ ?_
  · have T := mul_le_mul_of_nonneg_left (P x X' β β0) (show 0≤C*K by unfold C e; positivity)
    have Q := mul_le_mul_of_nonneg_right (le_max_left K₀ (max K₁ K₂))
      (Real.rpow_nonneg (norm_harmonic_radius_positive x).le (-β))
    have H : C*w₀≤K₀*normHarmonicRadius x^(-β) := by
      simpa only [w₀,K₀,mul_assoc] using T
    exact H.trans Q
  · have T := mul_le_mul_of_nonneg_left (P x X' (1+β) (by positivity))
      (show 0≤C*(3*v*K) by unfold C e v; positivity)
    have Q := mul_le_mul_of_nonneg_right ((le_max_left K₁ K₂).trans (le_max_right K₀ (max K₁ K₂)))
      (Real.rpow_nonneg (norm_harmonic_radius_positive x).le (-(1+β)))
    rw [show -(1+β)= -1-β by ring] at T Q
    have H : C*w₁≤K₁*normHarmonicRadius x^(-1-β) := by
      simpa only [w₁,K₁,mul_assoc] using T
    exact H.trans Q
  · have T := mul_le_mul_of_nonneg_left (P x X' (2+β) (by positivity))
      (show 0≤C*(9*v^2*K) by unfold C e v; positivity)
    have Q := mul_le_mul_of_nonneg_right ((le_max_right K₁ K₂).trans (le_max_right K₀ (max K₁ K₂)))
      (Real.rpow_nonneg (norm_harmonic_radius_positive x).le (-(2+β)))
    rw [show -(2+β)= -2-β by ring] at T Q
    have H : C*w₂≤K₂*normHarmonicRadius x^(-2-β) := by
      simpa only [w₂,K₂,mul_assoc] using T
    exact H.trans Q

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_fixed_matrix_pull_exact_sum
#print axioms EMClassification.norm_actual_original_fixed_rest_pull_weighted_two_jets

