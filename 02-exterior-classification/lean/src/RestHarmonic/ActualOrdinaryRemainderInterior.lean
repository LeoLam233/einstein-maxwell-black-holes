import integration_tod3.RestActualPhysicalAllOrderLaplacian
import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN

/-! Constant-coefficient interior regularity on the actual scaled
open ball, with explicit source first derivatives. Ordinary
Cartesian commutations have no coordinate/gauge losses. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_Cartesian_word_perm_physically_smooth
    (U : Set SpaceModel) (O : IsOpen U) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f U) {as bs : List Ix3} (H : as.Perm bs) :
    EqOn (restTrueCartesianIterated as f) (restTrueCartesianIterated bs f) U := by
  induction H with
  | nil => exact fun _ _=>rfl
  | cons a p ih => exact rest_actual_repeated_Cartesian_congr_open U O _ _ ih [a]
  | swap a b ds =>
    intro x hx
    let g := restTrueCartesianIterated ds f
    have e := (rest_actual_repeated_Cartesian_smooth_on_open U O f F ds x hx).contDiffAt (O.mem_nhds hx)
    exact rest_actual_graphHessian_symmetric_at g x (e.of_le (by simp)) b a
  | trans _ _ h₁ h₂ => exact fun _ hx=>(h₁ hx).trans (h₂ hx)

theorem rest_actual_clear_Laplacian_commutes_actual_Cartesian_word
    (U : Set SpaceModel) (O : IsOpen U) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f U) (ds : List Ix3) :
    EqOn (graphCoreLaplacian (restTrueCartesianIterated ds f))
      (restTrueCartesianIterated ds (graphCoreLaplacian f)) U := by
  intro x hx
  rw [rest_actual_ordinary_Laplace_iterated_same_derivative_words U O f F ds x hx]
  unfold graphCoreLaplacian
  apply Finset.sum_congr rfl
  intro i _
  change restTrueCartesianIterated ([i,i]++ds) f x=restTrueCartesianIterated (ds++[i,i]) f x
  exact rest_actual_Cartesian_word_perm_physically_smooth U O f F (List.perm_append_comm) hx

theorem rest_actual_unit_flat_interior_Hessian_from_zeroth_and_source_C1 :
    ∃ K≥0,∀ (u f : SpaceModel→ℝ) (U S : ℝ),0≤U→0≤S→
      ContDiffOn ℝ 2 u (ball (0:SpaceModel) 2)→
      ContDiffOn ℝ 1 f (ball (0:SpaceModel) 2)→
      (∀ x∈ball (0:SpaceModel) 1,|u x|≤U)→
      (∀ x∈ball (0:SpaceModel) 1,|f x|≤S ∧ ∀ i : Ix3,|graphDir (endUnitAxis i) f x|≤S)→
      EqOn (graphCoreLaplacian u) f (ball (0:SpaceModel) 1)→
      ∀ a b : Ix3,|graphCoreHessian u 0 a b|≤K*(U+S) := by
  classical
  obtain ⟨C,C0,P⟩ := actualGraph_true_interior_uniform_Hessian_with_drift (1/2) (1/2) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨6*C,by positivity,?_⟩
  intro u f U S U0 S0 uS fS hb hs eq a b
  let A := fun _ : SpaceModel=>(1:Matrix Ix3 Ix3 ℝ)
  let B := fun (_ : Ix3) (_ : SpaceModel)=>(0:ℝ)
  have s' : 0≤6*S := by positivity
  have fH : ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 1) (1/2) (6*S) f := by
    constructor
    · intro x hx
      exact (hs x hx).1.trans (by linarith only [S0])
    · intro x hx y hy
      have E := rest_actual_cartesian_values_Lipschitz f (ball (0:SpaceModel) 1) (convex_ball _ _)
        (fun z hz=>by
          have hz2 := ball_subset_ball (by norm_num : (1:ℝ)≤2) hz
          exact ((fS z hz2).contDiffAt (isOpen_ball.mem_nhds hz2)).differentiableAt (by norm_num))
        S S0 (fun z hz=>(hs z hz).2) x y hx hy
      have H := rest_unit_ball_distance_holder 0 x y hx hy (1/2) (by norm_num) (by norm_num)
      exact E.trans (by
        have M := mul_le_mul_of_nonneg_left H (by positivity : 0≤3*S)
        linarith only [M])
  have AP (i j : Ix3) :
      ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 1) (1/2) 1 (fun x=>A x i j) := by
    constructor
    · intro x _
      change |(1:Matrix Ix3 Ix3 ℝ) i j|≤1
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    · intro x _ y _
      change |(1:Matrix Ix3 Ix3 ℝ) i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤_
      rw [sub_self,abs_zero,one_mul]
      positivity
  have BP (i : Ix3) : ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 1) (1/2) 0 (B i) := by
    constructor
    · intro x _
      simp [B]
    · intro x _ y _
      simp [B]
  have As (x : SpaceModel) (hx : x∈ball (0:SpaceModel) 1) (i j : Ix3) : A x i j=A x j i := by
    change (1:Matrix Ix3 Ix3 ℝ) i j=(1:Matrix Ix3 Ix3 ℝ) j i
    simp [Matrix.one_apply,eq_comm]
  have AE (x : SpaceModel) (_hx : x∈ball (0:SpaceModel) 1) (v : SpaceModel) :
      (1/2:ℝ)*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i) := by
    apply rest_actual_spatial_coercivity_from_entry_price
    intro i j
    rw [show A x i j=(if i=j then 1 else 0) by simp [A,Matrix.one_apply],sub_self,abs_zero]
    norm_num
  have ax (x : SpaceModel) (hx : x∈ball (0:SpaceModel) 1) :
      actualNewtonMatrixContraction A (graphCoreHessian u) x=actualGraphDriftCorrectedLoad f B u x := by
    unfold actualNewtonMatrixContraction actualGraphDriftCorrectedLoad
    change (∑ i : Ix3,∑ j : Ix3,(1:Matrix Ix3 Ix3 ℝ) i j*graphCoreHessian u x i j)=_
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,B,Finset.sum_const_zero,sub_zero]
    have L (i : Ix3) : (∑ j : Ix3,if i=j then graphCoreHessian u x i j else 0)=graphCoreHessian u x i i := by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]
      · simp
    simp_rw [L]
    exact eq hx
  have E := P 0 1 (by norm_num) le_rfl u f A B U (6*S) U0 s'
    (by simpa only [mul_one] using uS) hb fH AP BP As AE ax 0
    (mem_ball_self (by norm_num)) a b
  rw [one_pow,one_mul] at E
  have L : U+6*S≤6*(U+S) := by linarith only [U0]
  exact E.trans ((mul_le_mul_of_nonneg_left L C0).trans_eq (by ring))

#print axioms rest_actual_Cartesian_word_perm_physically_smooth
#print axioms rest_actual_clear_Laplacian_commutes_actual_Cartesian_word
#print axioms rest_actual_unit_flat_interior_Hessian_from_zeroth_and_source_C1
end
end EMClassification.Tod3.RestHarmonic
