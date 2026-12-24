import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2
import integration_tod3.RestActualHarmonicQuadraticSource

/-! The normalized rest-frame sources are genuinely quadratic
in the first jets. Keeping the supremum and increment budgets
separate is essential: using a full Cα product norm of both
jets would introduce a B² term and defeat the C30R absorption. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_abs_finite_sum_le {I : Type*} [Fintype I] (u : I→ℝ) (B : ℝ)
    (H : ∀ i,|u i|≤B) : |∑ i,u i|≤(Fintype.card I:ℝ)*B := by
  have L : |∑ i,u i|≤∑ i,|u i| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) u
  refine (L.trans (Finset.sum_le_sum (fun i _=>H i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

theorem rest_abs_finite_double_sum_le {I : Type*} [Fintype I] (u : I→I→ℝ)
    (B : ℝ) (H : ∀ i j,|u i j|≤B) : |∑ i,∑ j,u i j|≤(Fintype.card I:ℝ)^2*B := by
  exact (rest_abs_finite_sum_le _ _ (fun i=>rest_abs_finite_sum_le (u i) B (H i))).trans_eq (by ring)

theorem rest_unit_ball_distance_holder
    (z x y : SpaceModel) (hx : x∈ball z 1) (hy : y∈ball z 1)
    (α : ℝ) (α0 : 0≤α) (α1 : α≤1) :
    ‖x-y‖≤2*‖x-y‖^α := by
  let d := ‖x-y‖
  have d2 : d≤2 := by
    have h := dist_triangle x z y
    rw [dist_comm z y,dist_eq_norm] at h
    have E := mem_ball.mp hx
    have F := mem_ball.mp hy
    change d≤dist x z+dist y z at h
    linarith only [h,E,F]
  by_cases hd : d=0
  · change d≤2*d^α
    rw [hd]
    positivity
  have d0 : 0<d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  have Z : d^(1-α)≤2 := calc
    _≤(2:ℝ)^(1-α) := Real.rpow_le_rpow d0.le d2 (sub_nonneg.mpr α1)
    _≤(2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [α0])
    _=_ := Real.rpow_one _
  change d≤2*d^α
  calc
    _=d^(1-α)*d^α := by rw [←Real.rpow_add d0,sub_add_cancel,Real.rpow_one]
    _≤_ := mul_le_mul_of_nonneg_right Z (Real.rpow_nonneg d0.le _)

theorem rest_actual_normalized_quadratic_source_Holder
    {I : Type*} [Fintype I] (z : SpaceModel) (α ρ A M T : ℝ)
    (α0 : 0≤α) (α1 : α≤1) (A0 : 0≤A) (M0 : 0≤M) (M1 : M≤1) (T0 : 0≤T)
    (coef : I→I→SpaceModel→ℝ) (jet : I→SpaceModel→ℝ)
    (cS : ∀ i j x,x∈ball z 1→|coef i j x|≤A)
    (cD : ∀ i j x y,x∈ball z 1→y∈ball z 1→|coef i j x-coef i j y|≤A*M*‖x-y‖)
    (jS : ∀ i x,x∈ball z 1→|jet i x|≤M)
    (jD : ∀ i x y,x∈ball z 1→y∈ball z 1→|jet i x-jet i y|≤T*‖x-y‖) :
    ActualGraphLocalScalarHolderBound (ball z 1) α
      (4*ρ^2*(Fintype.card I:ℝ)^2*A*M*(M+T))
      (fun x=>ρ^2*∑ i,∑ j,coef i j x*jet i x*jet j x) := by
  let n : ℝ := Fintype.card I
  let f (x : SpaceModel) (i j : I) := coef i j x*jet i x*jet j x
  have AA : 0≤A*M*(M+T) := by positivity
  have W : A*M*M≤A*M*(M+T) := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right T0) (mul_nonneg A0 M0)
  constructor
  · intro x hx
    have a := rest_abs_finite_double_sum_le (f x) (A*M*M)
      (fun i j=>rest_abs_mul_three _ _ _ _ _ _ (cS i j x hx) (jS i x hx) (jS j x hx))
    change |ρ^2*(∑ i,∑ j,f x i j)|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans ?_
    have C := mul_le_mul_of_nonneg_left W (by positivity : 0≤ρ^2*n^2)
    change ρ^2*(n^2*(A*M*M))≤4*ρ^2*n^2*A*M*(M+T)
    nlinarith only [C,mul_nonneg (sq_nonneg ρ) (mul_nonneg (sq_nonneg n) AA)]
  · intro x hx y hy
    let d := ‖x-y‖
    have d0 : 0≤d := norm_nonneg _
    have T0' : 0≤T*d := mul_nonneg T0 d0
    have p (i j : I) : |f x i j-f y i j|≤2*A*M*(M+T)*d := by
      let a := coef i j
      let v := jet i
      let w := jet j
      have J : f x i j-f y i j=
          (a x-a y)*v x*w x+a y*(v x-v y)*w x+a y*v y*(w x-w y) := by
        unfold f a v w
        ring
      rw [J]
      have K := (abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add
          (rest_abs_mul_three _ _ _ _ _ _ (cD i j x y hx hy) (jS i x hx) (jS j x hx))
          (rest_abs_mul_three _ _ _ _ _ _ (cS i j y hy) (jD i x y hx hy) (jS j x hx))))
        (rest_abs_mul_three _ _ _ _ _ _ (cS i j y hy) (jS i y hy) (jD j x y hx hy)))
      have L : A*M*d*M*M≤A*M*M*d := by
        refine (show A*M*d*M*M=(A*M*M*d)*M by ring).le.trans ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left M1 (by positivity : 0≤A*M*M*d)
      have H : 0≤A*M*M*d := by positivity
      exact K.trans (by change A*M*d*M*M+A*(T*d)*M+A*M*(T*d)≤_; linarith only [L,H])
    have V := rest_abs_finite_double_sum_le (fun i j=>f x i j-f y i j) (2*A*M*(M+T)*d) p
    change |ρ^2*(∑ i,∑ j,f x i j)-ρ^2*(∑ i,∑ j,f y i j)|≤_
    rw [←mul_sub,←Finset.sum_sub_distrib]
    simp_rw [←Finset.sum_sub_distrib]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left V (sq_nonneg _)).trans ?_
    have e := rest_unit_ball_distance_holder z x y hx hy α α0 α1
    have A1 := mul_le_mul_of_nonneg_left e (by positivity : 0≤2*ρ^2*n^2*A*M*(M+T))
    change ρ^2*(n^2*(2*A*M*(M+T)*d))≤4*ρ^2*n^2*A*M*(M+T)*d^α
    linarith only [A1]

#print axioms rest_unit_ball_distance_holder
#print axioms rest_actual_normalized_quadratic_source_Holder
end
end EMClassification.Tod3.RestHarmonic
