import TOD2_NORM_FINITE_TWO_JET_SUM_R3
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! One fixed orthogonal end rotation changes neither of the
two ordinary derivative orders. The derivative is taken in the
same real rotated point (including the full second chain rule). -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2200000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_cartesian_axis_expansion (u : E) :
    u=∑i:Ix3,u i • endUnitAxis i := by
  ext j
  change u j=(∑i:Ix3,u i • endUnitAxis i) j
  have e (i : Ix3) : endUnitAxis i j=if i=j then 1 else (0:ℝ) := rfl
  simp [e,mul_ite]

theorem norm_actual_spatial_coordinate_abs_le (u : E) (j : Ix3) : |u j|≤‖u‖ := by
  have H : (u j)^2≤‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,pow_two]
    simpa only [pow_two] using (Finset.single_le_sum (fun i (_:i∈Finset.univ)=>mul_self_nonneg (u i)) (Finset.mem_univ j))
  rw [←sq_abs (u j)] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

theorem norm_actual_ordinary_axis_read (f : E→ℝ) (x u : E) :
    D f u x=∑i:Ix3,u i*D f (endUnitAxis i) x := by
  unfold normActualOrdinaryPartial
  rw [show fderiv ℝ f x u=fderiv ℝ f x (∑i:Ix3,u i • endUnitAxis i) from
    congrArg (fderiv ℝ f x) (norm_actual_cartesian_axis_expansion u)]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem norm_actual_ordinary_double_axis_read
    (f : E→ℝ) (x u v : E) (h : ContDiffAt ℝ 2 f x) :
    D (D f u) v x=∑i:Ix3,∑j:Ix3,u i*v j*D (D f (endUnitAxis i)) (endUnitAxis j) x := by
  have e : D f u=(fun y=>∑i:Ix3,u i*D f (endUnitAxis i) y) :=
    funext (fun y=>norm_actual_ordinary_axis_read f y u)
  rw [e,norm_actual_partial_finite_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i _
    have R := norm_actual_ordinary_partial_mul (fun _ : E=>u i) (D f (endUnitAxis i)) x v
      (differentiableAt_const _) (norm_actual_ordinary_partial_C1 f x _ h)
    rw [R]
    have O : D (fun _ : E=>u i) v x=0 := by simp [normActualOrdinaryPartial]
    rw [O,zero_mul,zero_add,norm_actual_ordinary_axis_read,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>by ring)
  · intro i _
    exact (norm_actual_ordinary_partial_C1 f x (endUnitAxis i) h).const_mul (u i)

theorem norm_actual_rotate_scalar_ordinary_partials
    (f : E→ℝ) (Q : E→L[ℝ]E) (x u v : E) (h : ContDiffAt ℝ 2 f (Q x)) :
    D (fun y=>f (Q y)) u x=D f (Q u) (Q x) ∧
    D (D (fun y=>f (Q y)) u) v x=D (D f (Q u)) (Q v) (Q x) := by
  have rule {g : E→ℝ} {y d : E} (a : DifferentiableAt ℝ g (Q y)) :
      D (fun z=>g (Q z)) d y=D g (Q d) (Q y) := by
    unfold normActualOrdinaryPartial
    exact congrArg (fun L:E→L[ℝ]ℝ=>L d) (a.hasFDerivAt.comp y Q.hasFDerivAt).fderiv
  refine ⟨rule (h.differentiableAt (by decide)),?_⟩
  have near : D (fun y=>f (Q y)) u=ᶠ[𝓝 x] (fun y=>D f (Q u) (Q y)) :=
    (Q.continuous.continuousAt.eventually (h.eventually (by decide))).mono
      (fun _ h'=>rule (h'.differentiableAt (by decide)))
  exact (congrArg (fun L:E→L[ℝ]ℝ=>L v) near.fderiv_eq).trans
    (rule (norm_actual_ordinary_partial_C1 f (Q x) (Q u) h))

theorem norm_actual_rotated_scalar_words_price
    (f : E→ℝ) (Q : E→L[ℝ]E) (q : ∀u:E,‖Q u‖=‖u‖) (x : E)
    (h : ContDiffAt ℝ 2 f (Q x)) (P₁ P₂ : ℝ) (i j : Ix3)
    (first : ∀k:Ix3,|D f (endUnitAxis k) (Q x)|≤P₁)
    (second : ∀k l:Ix3,|D (D f (endUnitAxis k)) (endUnitAxis l) (Q x)|≤P₂) :
    |D (fun y=>f (Q y)) (endUnitAxis i) x|≤3*P₁ ∧
    |D (D (fun y=>f (Q y)) (endUnitAxis i)) (endUnitAxis j) x|≤9*P₂ := by
  obtain ⟨A,B⟩ := norm_actual_rotate_scalar_ordinary_partials f Q x (endUnitAxis i) (endUnitAxis j) h
  have coord (k l : Ix3) : |Q (endUnitAxis k) l|≤1 :=
    (norm_actual_spatial_coordinate_abs_le _ _).trans_eq
      ((q (endUnitAxis k)).trans (norm_original_end_axis_unit k))
  constructor
  · rw [A,norm_actual_ordinary_axis_read]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑_k:Ix3,1*P₁ := Finset.sum_le_sum (fun k _=>by
        rw [abs_mul]
        exact mul_le_mul (coord i k) (first k) (abs_nonneg _) zero_le_one)
      _=_ := by simp
  · rw [B,norm_actual_ordinary_double_axis_read f (Q x) _ _ h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑k:Ix3,∑l:Ix3,|Q (endUnitAxis i) k*Q (endUnitAxis j) l*
          D (D f (endUnitAxis k)) (endUnitAxis l) (Q x)| :=
        Finset.sum_le_sum (fun k _=>Finset.abs_sum_le_sum_abs _ _)
      _≤∑_k:Ix3,∑_l:Ix3,1*P₂ := Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun l _=>by
        rw [abs_mul,abs_mul]
        exact mul_le_mul ((mul_le_mul (coord i k) (coord j l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
          (second k l) (abs_nonneg _) zero_le_one))
      _=_ := by simp;ring

end
end EMClassification
#print axioms EMClassification.norm_actual_ordinary_double_axis_read
#print axioms EMClassification.norm_actual_rotate_scalar_ordinary_partials
#print axioms EMClassification.norm_actual_rotated_scalar_words_price

