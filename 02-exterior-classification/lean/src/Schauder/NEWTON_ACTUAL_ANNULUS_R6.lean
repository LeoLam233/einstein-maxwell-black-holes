import TOD4_SCHAUDER_NEWTON_ACTUAL_REFLECTION_R3

/-! Exact zero average of every true Newton Hessian slot on every
centered closed annulus avoiding the pole. Reflections cancel
off-diagonal entries; coordinate swaps and the actual trace identity
cancel the three diagonal integrals. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def graphNewtonAnnulus (a b : ℝ) := {x : SpaceModel | a≤‖x‖ ∧ ‖x‖≤b}

theorem graphNewtonAnnulus_compact (a b : ℝ) : IsCompact (graphNewtonAnnulus a b) := by
  apply (isCompact_closedBall (0 : SpaceModel) b).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact hy.2

theorem actualNewtonHessian_integrable_annulus (a b : ℝ) (ha : 0<a) (i j : Ix3) :
    IntegrableOn (fun x=>graphNewtonHessian x i j) (graphNewtonAnnulus a b) := by
  apply ContinuousOn.integrableOn_compact (graphNewtonAnnulus_compact a b)
  intro x h
  have hx : x≠0 := by
    intro hz
    exact (not_le_of_gt ha) (show a≤0 by simpa only [hz,norm_zero] using h.1)
  have hR (p : ℝ) : ContinuousAt (fun x=>graphNewtonQ x^p) x :=
    (actualGraphNewtonQ_rpow x 0 p hx).continuousAt
  have hCi (i : Ix3) : ContinuousAt (fun x : SpaceModel=>x i) x := by
    let P : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    exact P.continuous.continuousAt
  have Cε : ContinuousAt (fun _ : SpaceModel=>(if i=j then (1:ℝ) else 0)) x := continuousAt_const
  have C₃ : ContinuousAt (fun _ : SpaceModel=>(3:ℝ)) x := continuousAt_const
  have Cn : ContinuousAt (fun _ : SpaceModel=>graphNewtonScale) x := continuousAt_const
  have hA := (hR (-(3/2):ℝ)).mul Cε
  have hB := ((C₃.mul (hR (-(5/2):ℝ))).mul (hCi i)).mul (hCi j)
  exact (Cn.mul (hA.sub hB)).continuousWithinAt

theorem actualNewtonHessian_annulus_cancellation
    (a b : ℝ) (ha : 0<a) (i j : Ix3) :
    (∫ x in graphNewtonAnnulus a b,graphNewtonHessian x i j)=0 := by
  by_cases h : i=j
  · subst j
    let C := fun i : Ix3=>∫ x in graphNewtonAnnulus a b,graphNewtonHessian x i i
    have const (k : Ix3) : C k=C 0 := by
      let σ := Equiv.swap k 0
      let e : Ix3→ℝ := fun _=>1
      have he : ∀ x,e x^2=1 := by intro x; norm_num [e]
      have I := actualNewton_radialIntegral_perm σ e he a b (fun x=>graphNewtonHessian x k k)
      have hr : (fun x=>graphNewtonHessian (graphSignedPermIsometry σ e he x) k k) =
          (fun x=>graphNewtonHessian x 0 0) := by
        funext x
        rw [graphSignedPerm_hessian]
        simp [σ,e]
      change (∫ x in graphNewtonAnnulus a b,graphNewtonHessian (graphSignedPermIsometry σ e he x) k k) =
        C k at I
      rw [hr] at I
      exact I.symm
    have trace : (∑ k : Ix3,C k)=0 := by
      have hi (k : Ix3) : Integrable (fun x=>graphNewtonHessian x k k)
          (volume.restrict (graphNewtonAnnulus a b)) := actualNewtonHessian_integrable_annulus a b ha k k
      have H : (∫ x in graphNewtonAnnulus a b,∑ k : Ix3,graphNewtonHessian x k k)=
          ∑ k : Ix3,C k := integral_finsetSum _ (fun k _=>hi k)
      rw [←H]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      apply graphNewtonHessian_trace_off_center
      intro h0
      exact (not_le_of_gt ha) (show a≤0 by simpa only [h0,norm_zero] using hx.1)
    simp only [const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at trace
    change C i=0
    rw [const i]
    linarith only [trace]
  · let e : Ix3→ℝ := fun k=>if k=i then -1 else 1
    have he : ∀ k,e k^2=1 := by intro k; by_cases hki : k=i <;> norm_num [e,hki]
    have I := actualNewton_radialIntegral_perm (Equiv.refl Ix3) e he a b (fun x=>graphNewtonHessian x i j)
    have hr : (fun x=>graphNewtonHessian (graphSignedPermIsometry (Equiv.refl Ix3) e he x) i j) =
        (fun x=>-graphNewtonHessian x i j) := by
      funext x
      rw [graphSignedPerm_hessian]
      simp [e,Ne.symm h]
    change (∫ x in graphNewtonAnnulus a b,graphNewtonHessian
      (graphSignedPermIsometry (Equiv.refl Ix3) e he x) i j)=_ at I
    rw [hr,integral_neg] at I
    change -(∫ x in graphNewtonAnnulus a b,graphNewtonHessian x i j) =
      (∫ x in graphNewtonAnnulus a b,graphNewtonHessian x i j) at I
    linarith only [I]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewtonHessian_integrable_annulus
#print axioms EMClassification.Tod4.actualNewtonHessian_annulus_cancellation