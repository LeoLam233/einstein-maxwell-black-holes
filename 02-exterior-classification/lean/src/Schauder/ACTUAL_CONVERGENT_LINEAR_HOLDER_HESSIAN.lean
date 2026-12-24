import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_JET_SCALE_R2
import TOD4_SCHAUDER_ACTUAL_CONVERGENT_COMMON_HOLDER_HESSIAN_R2

/-! On a convergent family of actual written principal matrices,
the common Hölder estimate is uniform and linear in the data. The scale normalizes the actual solution and all of its
weak jets simultaneously, not just the right hand side. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1750000 in
theorem actualGraph_true_convergent_operators_linear_Holder_Hessian
    (z : SpaceModel) (R α c : ℝ) (hR : 0<R) (hα : 0<α) (hα₁ : α<1)
    (As : ℕ→SpaceModel→Matrix Ix3 Ix3 ℝ) (A₀ : Matrix Ix3 Ix3 ℝ)
    (sym₀ : ∀ i j,A₀ i j=A₀ j i)
    (pos : ∀ q : Tangent,q≠0→0<spinPhysicalQuadratic A₀ q)
    (sym : ∀ n x,x∈ball z R→∀ i j,As n x i j=As n x j i)
    (AH : ∀ n i j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (fun x=>As n x i j))
    (AL : ∀ i j,Tendsto (fun n=>As n z i j) atTop (𝓝 (A₀ i j))) :
    ∃ ρ>0,∃ C≥0,∀ᶠ n in atTop,∀ (u src : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
      (w : Ix3→Ix3→SpaceModel→ℝ) (b : ℝ),0<b →
      ActualGraphLocalScalarHolderBound (closedBall z R) α b u →
      ActualGraphLocalScalarHolderBound (closedBall z R) α b src →
      (∀ j,ActualGraphLocalScalarHolderBound (closedBall z R) α b (v j)) →
      MemLp u 2 ((volume : Measure SpaceModel).restrict (ball z R)) →
      (∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict (ball z R))) →
      (∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict (ball z R))) →
      (∀ j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis j) u (v j)) →
      (∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis i) (v j) (w i j)) →
      (∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z R),
        actualNewtonMatrixContraction (As n) (fun x i j=>w i j x) x=src x) →
      ContDiffOn ℝ 2 u (ball z ρ) ∧
        ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α (C*b) (fun x=>graphCoreHessian u x i j) := by
  let c' := max c 1
  have c'₀ : 0≤c' := zero_le_one.trans (le_max_right _ _)
  obtain ⟨ρ,ρ₀,C,C₀,Est⟩ := actualGraph_original_convergent_coefficients_share_one_Holder_Hessian_price
    z R α c' hR hα hα₁ c'₀ As A₀ sym₀ pos sym
    (fun n i j=>actualGraph_Holder_local_mono_constant _ α c c' (le_max_left _ _) _ (AH n i j)) AL
  refine ⟨ρ,ρ₀,C,C₀,?_⟩
  filter_upwards [Est] with n Est'
  let A := As n
  intro u src v w b b₀ uH srcH vH uI vI wI du dv eq
  have normHolder (f : SpaceModel→ℝ)
      (H : ActualGraphLocalScalarHolderBound (closedBall z R) α b f) :
      ActualGraphLocalScalarHolderBound (closedBall z R) α c' (fun x=>b⁻¹*f x) := by
    have T := actualGraph_Holder_local_scalar_scaled (closedBall z R) α b b⁻¹ f H
    rw [abs_of_pos (inv_pos.mpr b₀),inv_mul_cancel₀ b₀.ne'] at T
    exact actualGraph_Holder_local_mono_constant _ α 1 c' (le_max_right _ _) _ T
  have E (x : SpaceModel) :
      actualNewtonMatrixContraction A (fun y i j=>b⁻¹*w i j y) x=
      b⁻¹*actualNewtonMatrixContraction A (fun y i j=>w i j y) x := by
    unfold actualNewtonMatrixContraction
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have eq' := eq.mono (fun x hx=>(E x).trans (congrArg (fun s : ℝ=>b⁻¹*s) hx))
  have J := Est' (fun x=>b⁻¹*u x) (fun x=>b⁻¹*src x) (fun j x=>b⁻¹*v j x)
    (fun i j x=>b⁻¹*w i j x) (normHolder _ uH) (normHolder _ srcH) (fun j=>normHolder _ (vH j))
    (uI.const_mul _) (fun j=>(vI j).const_mul _) (fun i j=>(wI i j).const_mul _)
    (fun j=>actualFilling_same_written_weak_derivative_scalar_scale _ _ _ _ _ b⁻¹ (du j))
    (fun i j=>actualFilling_same_written_weak_derivative_scalar_scale _ _ _ _ _ b⁻¹ (dv i j)) eq'
  let U := fun x=>b⁻¹*u x
  have exactU : (fun x=>b*U x)=u := by
    funext x
    change b*(b⁻¹*u x)=u x
    rw [←mul_assoc,mul_inv_cancel₀ b₀.ne',one_mul]
  have uC : ContDiffOn ℝ 2 u (ball z ρ) := by
    have S : ContDiffOn ℝ 2 (fun x=>b*U x) (ball z ρ) := contDiffOn_const.mul J.1
    rwa [exactU] at S
  refine ⟨uC,fun i j=>?_⟩
  have E2 (x : SpaceModel) (hx : x∈ball z ρ) :
      graphCoreHessian u x i j=b*graphCoreHessian U x i j := by
    rw [←exactU]
    exact actualFilling_same_written_Hessian_scalar_scale _ isOpen_ball U b J.1 x hx i j
  have T := actualGraph_Holder_local_scalar_scaled (ball z ρ) α C b (fun x=>graphCoreHessian U x i j) (J.2 i j)
  rw [abs_of_pos b₀,mul_comm b C] at T
  exact ⟨fun x hx=>by
    change |graphCoreHessian u x i j| ≤ C*b
    rw [E2 x hx]; exact T.1 x hx,
    fun x hx y hy=>by
      change |graphCoreHessian u x i j-graphCoreHessian u y i j| ≤ C*b*‖x-y‖^α
      rw [E2 x hx,E2 y hy]; exact T.2 x hx y hy⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_convergent_operators_linear_Holder_Hessian
