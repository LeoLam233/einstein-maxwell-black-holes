import C30RSeatSpin.OriginalPhysicalTheSameActualScaledMaterialOverlapBuildsItsIsometricFourFrameAndTheIdenticalNativeGraphDifferentialR2

/-! The true material graph and the true native graph describe the
same events in an open stationary window. There is no need to assume
a separately invertible spatial regraph: the four-dimensional
overlap is invertible and the material graph has three genuine
independent tangent columns. The actual derivative of its spatial
projection is therefore an isomorphism in the same three dimensions. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- At the same actual written event, the genuine three-dimensional
graph coordinate derivative is forced to be nonsingular by the
exact four-dimensional transition. No inverse graph chart is
assumed or selected. -/
theorem c30rTod2_the_actual_invertible_four_dimensional_overlap_and_one_true_graph_make_the_literal_spatial_derivative_an_equivalence
    (f : SpaceTimeModel→SpaceTimeModel) (q : SpaceModel→SpaceModel)
    (h : SpaceModel→ℝ) (k : SpaceModel→SpaceTimeModel)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (X : x∈V)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (df : HasFDerivAt f J.toContinuousLinearMap (actualGraphTiltedRepackImmersion h x))
    (dq : DifferentiableAt ℝ q x) (dh : DifferentiableAt ℝ h x) (dk : DifferentiableAt ℝ k (q x))
    (same : EqOn (f∘actualGraphTiltedRepackImmersion h) (k∘q) V) :
    ∃ R : SpaceModel≃L[ℝ]SpaceModel,HasFDerivAt q R.toContinuousLinearMap x := by
  let j := actualGraphTiltedRepackImmersion h
  have jread (v : SpaceModel) : fderiv ℝ j x v=actualAxisRepack.symm (fderiv ℝ h x v,v) :=
    actualGraph_same_tilted_repack_immersion_true_differential h x v dh
  have dj : DifferentiableAt ℝ j x := by
    let D : SpaceModel→L[ℝ](ℝ×SpaceModel) := (fderiv ℝ h x).prod (ContinuousLinearMap.id ℝ SpaceModel)
    have b : HasFDerivAt (fun y=>(h y,y)) D x := dh.hasFDerivAt.prodMk (hasFDerivAt_id x)
    exact (actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp x b).differentiableAt
  have agrees : (f∘j)=ᶠ[𝓝 x] (k∘q) :=
    (Vo.eventually_mem X).mono (fun _ Y=>same Y)
  have read (v : SpaceModel) : J (fderiv ℝ j x v)=fderiv ℝ k (q x) (fderiv ℝ q x v) := by
    have a := (df.comp x dj.hasFDerivAt).fderiv
    have b := (dk.hasFDerivAt.comp x dq.hasFDerivAt).fderiv
    exact congrArg (fun R : SpaceModel→L[ℝ]SpaceTimeModel=>R v)
      (a.symm.trans (agrees.fderiv_eq.trans b))
  let D := fderiv ℝ q x
  have inject : Function.Injective D := by
    intro v w eq
    have image : J (fderiv ℝ j x v)=J (fderiv ℝ j x w) :=
      (read v).trans ((congrArg (fderiv ℝ k (q x)) eq).trans (read w).symm)
    have a := J.injective image
    rw [jread v,jread w] at a
    exact congrArg Prod.snd (actualAxisRepack.symm.injective a)
  have sur : Function.Surjective D := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inject
  let R : SpaceModel≃L[ℝ]SpaceModel := (LinearEquiv.ofBijective D.toLinearMap ⟨inject,sur⟩).toContinuousLinearEquiv
  have eq : R.toContinuousLinearMap=D := by ext v i; rfl
  exact ⟨R,eq.symm ▸ dq.hasFDerivAt⟩

/-- Feed the same real spacetime, height and material time directly
to the continuation reader. The true spatial comparison derivative
is a result of the measurement, not another price. -/
theorem c30rTod2_the_true_four_dimensional_event_overlap_pays_the_same_native_rim_reader_and_its_actual_spatial_tangent_equivalence
    (g B : Cov2) (α β : SpaceTimeModel→ℝ)
    (f : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (h : SpaceModel→ℝ) (k : SpaceModel→SpaceTimeModel) (q : SpaceModel→SpaceModel)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (X : x∈V)
    (clockScale clockShift scale : ℝ) (τ₀ : 0<clockScale) (a₀ : 0<scale)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let j := actualGraphTiltedRepackImmersion h
    (HasFDerivAt f J.toContinuousLinearMap (j x)) →
    (DifferentiableAt ℝ q x) → (DifferentiableAt ℝ h x) → (DifferentiableAt ℝ k (q x)) →
    (DifferentiableAt ℝ α (j x)) → (DifferentiableAt ℝ β (f (j x))) →
    j x∈U →
    EqOn (β∘f) (fun y=>clockScale*α y+clockShift) U →
    EqOn (f∘j) (k∘q) V →
    (∀ u v,chartB g (j x) u v=scale^2*chartB B (f (j x)) (J u) (J v)) →
    IsUnit (g (j x)).det → 0<graphActualClockSquare g α (j x) →
    ∃ (Q : SpaceModel≃L[ℝ]SpaceModel)
      (A : C30RTod2ActualScaledRimObservationReader B β (k (q x))) (E : SpaceModel≃L[ℝ]SpaceModel),
      HasFDerivAt q Q.toContinuousLinearMap x ∧
      A.g=g ∧ A.t=α ∧ A.x=j x ∧ A.η=scale*clockScale ∧
      (∀ v,A.I v=scale • J v) ∧ (∀ v,E v=scale • Q v) ∧
      ∀ v,A.I (fderiv ℝ j x v)=fderiv ℝ k (q x) (E v) := by
  intro j df dq dh dk αd βd Jx clock same metric inv tem
  obtain ⟨Q,Qd⟩ :=
    c30rTod2_the_actual_invertible_four_dimensional_overlap_and_one_true_graph_make_the_literal_spatial_derivative_an_equivalence
      f q h k V Vo x X J df dq dh dk same
  let D : SpaceModel→L[ℝ](ℝ×SpaceModel) := (fderiv ℝ h x).prod (ContinuousLinearMap.id ℝ SpaceModel)
  have dj : DifferentiableAt ℝ j x := by
    have b : HasFDerivAt (fun y=>(h y,y)) D x := dh.hasFDerivAt.prodMk (hasFDerivAt_id x)
    exact (actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp x b).differentiableAt
  obtain ⟨A,E,read⟩ :=
    c30rTod2_the_literal_same_physical_open_overlap_supplies_the_measured_scaled_rim_reader_and_the_actual_native_tangential_relabeling
      g B α β f U Uo j k q V Vo x X clockScale clockShift scale τ₀ a₀ J Q df Qd dj dk αd βd Jx clock same
      metric inv tem
  exact ⟨Q,A,E,Qd,read⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_invertible_four_dimensional_overlap_and_one_true_graph_make_the_literal_spatial_derivative_an_equivalence
#print axioms EMClassification.Tod4.c30rTod2_the_true_four_dimensional_event_overlap_pays_the_same_native_rim_reader_and_its_actual_spatial_tangent_equivalence
