import TOD4_SCHAUDER_ACTUAL_SCALED_AFFINE_HESSIAN
import TOD4_SCHAUDER_ACTUAL_AFFINE_SAME_H2_R2

/-! All weak information on a physical ball is read in the
same normalized unit chart, with its genuine density and
both slots of the actual scaled Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

def actualGraphAffineBall (z : SpaceModel) (R : ℝ) : Opens SpaceModel :=
  ⟨ball z R,isOpen_ball⟩

theorem actualGraph_affine_preimage_ball_finite
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) (x : SpaceModel) (R : ℝ) :
    IsFiniteMeasure ((volume : Measure SpaceModel).restrict
      ((actualGraphSchauderAffine z E)⁻¹' ball x R)) := by
  let a := actualGraphSchauderAffine z E
  have c : IsCompact (a.symm '' closedBall x R) := (isCompact_closedBall x R).image a.symm.continuous
  have s : a⁻¹' ball x R⊆a.symm '' closedBall x R := by
    intro y hy
    exact ⟨a y,ball_subset_closedBall hy,a.symm_apply_apply y⟩
  exact ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono s).trans_lt c.measure_lt_top⟩

theorem actualGraph_affine_ae_restrict_ball
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) (x : SpaceModel) (R : ℝ)
    (P : SpaceModel→Prop) (aP : ∀ᵐ x' ∂(volume : Measure SpaceModel).restrict (ball x R),P x') :
    ∀ᵐ y ∂(volume : Measure SpaceModel).restrict ((actualGraphSchauderAffine z E)⁻¹' ball x R),
      P (actualGraphSchauderAffine z E y) := by
  let a := actualGraphSchauderAffine z E
  have a' := (ae_restrict_iff' isOpen_ball.measurableSet).mp aP
  exact (ae_restrict_iff' (a.continuous.measurable isOpen_ball.measurableSet)).mpr
    ((actualGraph_affine_quasiMeasurePreserving z E).ae a')

theorem actualGraph_weak_and_L2_restrict_same_chart
    (Ω U : Opens SpaceModel) (s : (U : Set SpaceModel)⊆Ω)
    (u v : SpaceModel→ℝ) (d : SpaceModel)
    (a : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω))
    (b : TestedWeakDerivative volume Ω d u v) :
    MemLp u 2 ((volume : Measure SpaceModel).restrict U) ∧ TestedWeakDerivative volume U d u v := by
  exact ⟨a.mono_measure (Measure.restrict_mono s le_rfl),
    fun φ hφ=>b φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans s⟩⟩

set_option maxHeartbeats 1050000 in
theorem actualGraph_scaled_affine_ball_weak_equation
    (z : SpaceModel) (R r : ℝ) (hr : 0<r)
    (L K : Matrix Ix3 Ix3 ℝ) (lk : L*K=1) (kl : K*L=1)
    (u src : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (du : ∀ j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis i) (v j) (w i j))
    (eq : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z R),
      actualNewtonMatrixContraction A (fun x i j=>w i j x) x=src x)
    (size : 2*r*‖(actualGraphMatrixCoordinateEquiv L K lk kl).toContinuousLinearMap‖<R) :
    let E₀ := actualGraphMatrixCoordinateEquiv L K lk kl
    let p := actualGraph_scaled_inverse_pair L K lk kl r hr.ne'
    let E := actualGraphMatrixCoordinateEquiv (r • L) (r⁻¹ • K) p.1 p.2
    let a := actualGraphSchauderAffine z E
    let O := actualGraphAffineBall (0:SpaceModel) 2
    let μ := (volume : Measure SpaceModel).restrict O
    let U := u∘a
    let V := fun j x=>∑ k : Ix3,r*L k j*v k (a x)
    let W := fun i j x=>∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*w l k (a x))
    let Q := actualGraphNormalizedCoefficient A K.transpose E₀.toContinuousLinearMap z r
    let g := fun x=>r^2*src (a x)
    (∀ x∈closedBall (0:SpaceModel) 2,a x∈ball z R) ∧
    MemLp U 2 μ ∧ (∀ j,MemLp (V j) 2 μ) ∧ (∀ i j,MemLp (W i j) 2 μ) ∧
    (∀ j,TestedWeakDerivative volume O (endUnitAxis j) U (V j)) ∧
    (∀ i j,TestedWeakDerivative volume O (endUnitAxis i) (V j) (W i j)) ∧
    ∀ᵐ x ∂μ,actualNewtonMatrixContraction Q (fun x i j=>W i j x) x=g x := by
  intro E₀ p E a O μ U V W Q g
  let Ω := actualGraphAffineBall z R
  let O' : Opens SpaceModel := ⟨a⁻¹' Ω,Ω.isOpen.preimage a.continuous⟩
  let _ : IsFiniteMeasure ((volume : Measure SpaceModel).restrict (Ω : Set SpaceModel)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall z R).measure_lt_top⟩
  let _ : IsFiniteMeasure ((volume : Measure SpaceModel).restrict (a⁻¹' (Ω : Set SpaceModel))) :=
    actualGraph_affine_preimage_ball_finite z E z R
  obtain ⟨mU,mV,mW,dU,dV⟩ := actualGraph_affine_same_H2_weak_jets z E Ω u v w iu iv iw du dv
  obtain ⟨e,ax⟩ := actualGraph_scaled_real_affine_is_same_map L K lk kl r hr.ne'
  have axis (i j : Ix3) : (E (endUnitAxis i)).ofLp j=r*L j i := ax i j
  have ident (y : SpaceModel) : a y=z+r • E₀ y := by
    change z+E y=z+r • E₀ y
    rw [e y]
  have inside (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) :
      a x∈ball z R := by
    have h : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [ident,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have b := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm E₀.toContinuousLinearMap x).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg _))) hr.le
    exact b.trans_lt (by linarith only [size])
  have s : (O : Set SpaceModel)⊆O' := fun x hx=>inside x (ball_subset_closedBall hx)
  have t := Measure.restrict_mono s (le_refl (volume : Measure SpaceModel))
  simp only [axis] at mV mW dU dV
  have m₀ : MemLp U 2 μ := mU.mono_measure t
  have m₁ (j : Ix3) : MemLp (V j) 2 μ := (mV j).mono_measure t
  have m₂ (i j : Ix3) : MemLp (W i j) 2 μ := (mW i j).mono_measure t
  have d₀ (j : Ix3) : TestedWeakDerivative volume O (endUnitAxis j) U (V j) :=
    (actualGraph_weak_and_L2_restrict_same_chart O' O s U (V j) _ mU (dU j)).2
  have d₁ (i j : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) (V j) (W i j) :=
    (actualGraph_weak_and_L2_restrict_same_chart O' O s (V j) (W i j) _ (mV j) (dV i j)).2
  refine ⟨inside,m₀,m₁,m₂,d₀,d₁,?_⟩
  have H : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict O',
      actualNewtonMatrixContraction A (fun x i j=>w i j x) (a y)=src (a y) :=
    actualGraph_affine_ae_restrict_ball z E z R
      (fun x=>actualNewtonMatrixContraction A (fun x i j=>w i j x) x=src x) eq
  have e' : ∀ᵐ y ∂μ,actualNewtonMatrixContraction A (fun x i j=>w i j x) (a y)=src (a y) :=
    (ae_restrict_iff' O.isOpen.measurableSet).mpr
      (((ae_restrict_iff' O'.isOpen.measurableSet).mp H).mono (fun _ hy hp=>hy (s hp)))
  apply e'.mono
  intro y hy
  have eQ : Q y=K*A (a y)*K.transpose := by
    unfold Q actualGraphNormalizedCoefficient
    rw [Matrix.transpose_transpose,ident]
    rfl
  rw [show actualNewtonMatrixContraction Q (fun x i j=>W i j x) y=
      actualGraphMatrixPair (Q y) (fun i j=>W i j y) from rfl,eQ]
  exact actualGraph_scaled_same_original_principal_equation L K (A (a y))
    (fun i j=>w i j (a y)) lk r (src (a y)) hy

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_preimage_ball_finite
#print axioms EMClassification.Tod4.actualGraph_affine_ae_restrict_ball
#print axioms EMClassification.Tod4.actualGraph_weak_and_L2_restrict_same_chart
#print axioms EMClassification.Tod4.actualGraph_scaled_affine_ball_weak_equation
