import TOD6_OTHER_END_ACTUAL_PHYSICAL_LIP_PRODUCES_BOTH_NATIVE_EIGENROWS_R7
import TOD6_OTHER_END_ACTUAL_NULL_PAIR_SAME_SCREEN_LINEAR_SPLIT_R2
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY
open Set Function Matrix
open scoped Matrix BigOperators
namespace EMClassification.Tod3.Recovery
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel
variable {Y:Type*} [AddCommGroup Y] [Module ℝ Y]

private def knFiniteFaceRealCoordinateBasis : (Ix4→ℝ) ≃ₗ[ℝ] E where
  toFun:=WithLp.toLp 2
  invFun:=fun z i=>z i
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

private def knFiniteFaceLinearTensor (B:ChartBilinear):E→ₗ[ℝ]E→ₗ[ℝ]ℝ where
  toFun u:=(B u).toLinearMap
  map_add' u v:=by ext w;exact congrArg (fun q:E→L[ℝ]ℝ=>q w) (map_add B u v)
  map_smul' a u:=by ext w;exact congrArg (fun q:E→L[ℝ]ℝ=>q w) (map_smul B a u)

private theorem kn_finite_face_original_coordinate_congruence (G:Cov2) (x:E) (J:FourMatrix) (i j:Ix4):
    (J.transpose*G x*J) i j=chartB G x (knFiniteFaceRealCoordinateBasis (fun a=>J a i)) (knFiniteFaceRealCoordinateBasis (fun a=>J a j)):=by
  rw [chartB_eval]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  change J a i*G x a b*J b j=G x a b*(J a i*J b j)
  ring

private theorem kn_finite_face_original_evaluation_by_left_axis_rows (G:Cov2) (x k w:E):
    chartB G x k w=∑j:Ix4,w j*∑i:Ix4,k i*G x i j:=by
  rw [chartB_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  ring

theorem kn_actual_the_same_original_coordinate_Hodge_of_any_true_skew_two_form_with_zero_null_lip_mixed_readings_has_zero_mixed_readings_without_assuming_its_dual_value_or_a_preselected_orthonormal_frame
    (G F:Cov2) (x k l:E) (s:ℝ) (hs:s=1 ∨ s= -1) (det:(G x).det<0)
    (S₂:(Fin 2→ℝ)≃ₗ[ℝ]Y) (P:Y→ₗ[ℝ]E) (inj:Injective P)
    (sy:∀u v:E,chartB G x u v=chartB G x v u) (alt:∀u v:E,chartB F x u v= -chartB F x v u)
    (nk:chartB G x k k=0) (nl:chartB G x l l=0) (nn:chartB G x k l≠0)
    (screen:∀v:E,v∈P.range ↔ chartB G x k v=0 ∧ chartB G x l v=0)
    (mixed:∀y:Y,chartB F x k (P y)=0 ∧ chartB F x l (P y)=0):
    ∀y:Y,chartB (writtenFixedHodge G F s) x k (P y)=0 ∧ chartB (writtenFixedHodge G F s) x l (P y)=0:=by
  let B:=knFiniteFaceLinearTensor (chartB G x)
  let A:=knFiniteFaceLinearTensor (chartB F x)
  have tan(y:Y):chartB G x k (P y)=0 ∧ chartB G x l (P y)=0:=(screen _).mp ⟨y,rfl⟩
  obtain ⟨L,read⟩:=other_end_actual_has_null_pair_and_same_screen_linear_equiv B sy k l nk nl nn P inj
    (fun y=>(tan y).1) (fun y=>(tan y).2) (fun w hu hv=>(screen w).mpr ⟨hu,hv⟩)
  obtain ⟨_,b,_,_,du,dv⟩:=other_end_actual_physical_same_lip_split_produces_both_native_eigenrows
    knFiniteFaceRealCoordinateBasis S₂ B A sy alt k l (fun i=>k i) (fun i=>l i) rfl rfl P L read nk nl nn tan mixed
    (G x) (F x) s hs det (fun J i j=>⟨kn_finite_face_original_coordinate_congruence G x J i j,kn_finite_face_original_coordinate_congruence F x J i j⟩)
  let D:=writtenFixedHodge G F s
  have eq:D x=physicalPointDual (G x) (F x) s:=writtenFixedHodge_eq_physical G F s x
  have one(n w:E) (a:ℝ) (row:∀j:Ix4,∑i:Ix4,n i*(physicalPointDual (G x) (F x) s) i j=a*(∑i:Ix4,n i*G x i j))
      (orth:chartB G x n w=0):chartB D x n w=0:=by
    rw [kn_finite_face_original_evaluation_by_left_axis_rows,eq]
    simp_rw [row]
    calc
      _=a*(∑j:Ix4,w j*∑i:Ix4,n i*G x i j):=by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _=0:=by rw [←kn_finite_face_original_evaluation_by_left_axis_rows,orth,mul_zero]
  exact fun y=>⟨one k (P y) b du (tan y).1,one l (P y) (-b) dv (tan y).2⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_coordinate_Hodge_of_any_true_skew_two_form_with_zero_null_lip_mixed_readings_has_zero_mixed_readings_without_assuming_its_dual_value_or_a_preselected_orthonormal_frame
