import C30RSeatSpin.OriginalPhysicalTheSameMeasuredFourDimensionalOverlapItselfMakesItsPositiveGraphSpatialDerivativeInvertibleR2

/-! When two smooth writers read the very same original events, the
actual nonsingular material writer pays the derivative of their
comparison. The original physical tensor pulled by both writers
then gives the metric compatibility automatically. This leaves
neither an independently privileged four-frame nor an externally
prescribed spatial tangent equivalence. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

theorem c30rTod2_the_same_actual_spacetime_events_and_the_true_material_derivative_pay_their_whole_coordinate_transition
    (X Y : SpaceTimeModel→M) (f : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (x : SpaceTimeModel) (xO : x∈O)
    (agree : EqOn (Y∘f) X O)
    (fd : DifferentiableAt ℝ f x)
    (yd : MDifferentiableAt STModel STModel Y (f x))
    (xd : Function.Injective (mfderiv STModel STModel X x)) :
    ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,HasFDerivAt f J.toContinuousLinearMap x ∧
      ∀ v,mfderiv STModel STModel Y (f x) (J v)=mfderiv STModel STModel X x v := by
  let D := fderiv ℝ f x
  have event : (Y∘f)=ᶠ[𝓝 x] X :=
    (Oo.eventually_mem xO).mono (fun _ Z=>agree Z)
  have eq (v : SpaceTimeModel) :
      mfderiv STModel STModel Y (f x) (D v)=mfderiv STModel STModel X x v := by
    have c := mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) x yd
      fd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v
    rw [event.mfderiv_eq (I:=STModel) (I':=STModel),fd.hasFDerivAt.hasMFDerivAt.mfderiv] at c
    exact c.symm
  have inj : Function.Injective D := by
    intro u v e
    apply xd
    exact (eq u).symm.trans ((congrArg (mfderiv STModel STModel Y (f x)) e).trans (eq v))
  have sur : Function.Surjective D := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj
  let J : SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have Je : J.toContinuousLinearMap=D := by ext v i; rfl
  exact ⟨J,Je.symm ▸ fd.hasFDerivAt,eq⟩

/-- The normalized material metric and the native metric both read
the same original tensor at the genuinely identical event. The true
first derivatives then construct both frame changes needed to move
the measured normal into the compact continuation book. -/
theorem c30rTod2_the_true_same_event_scaled_and_native_physical_writers_produce_both_measured_rim_frames_without_a_new_geometry_price
    (G : (p : M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)
    (g B : Cov2) (α β : SpaceTimeModel→ℝ)
    (X Y : SpaceTimeModel→M) (f : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (h : SpaceModel→ℝ) (k : SpaceModel→SpaceTimeModel) (q : SpaceModel→SpaceModel)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (xV : x∈V)
    (clockScale clockShift scale : ℝ) (τ₀ : 0<clockScale) (a₀ : 0<scale) :
    let j := actualGraphTiltedRepackImmersion h
    let z := j x
    z∈O→
    EqOn (Y∘f) X O →
    DifferentiableAt ℝ f z → MDifferentiableAt STModel STModel Y (f z) →
    Function.Injective (mfderiv STModel STModel X z) →
    DifferentiableAt ℝ q x → DifferentiableAt ℝ h x → DifferentiableAt ℝ k (q x) →
    DifferentiableAt ℝ α z → DifferentiableAt ℝ β (f z) →
    EqOn (β∘f) (fun y=>clockScale*α y+clockShift) O →
    EqOn (f∘j) (k∘q) V →
    (∀ u v,chartB g z u v=scale^2*G (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v)) →
    (∀ u v,chartB B (f z) u v=G (Y (f z)) (mfderiv STModel STModel Y (f z) u) (mfderiv STModel STModel Y (f z) v)) →
    IsUnit (g z).det → 0<graphActualClockSquare g α z →
    ∃ (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Q : SpaceModel≃L[ℝ]SpaceModel)
      (A : C30RTod2ActualScaledRimObservationReader B β (k (q x))) (E : SpaceModel≃L[ℝ]SpaceModel),
      HasFDerivAt f J.toContinuousLinearMap z ∧ HasFDerivAt q Q.toContinuousLinearMap x ∧
      A.g=g ∧ A.t=α ∧ A.x=z ∧ A.η=scale*clockScale ∧
      (∀ v,A.I v=scale • J v) ∧ (∀ v,E v=scale • Q v) ∧
      ∀ v,A.I (fderiv ℝ j x v)=fderiv ℝ k (q x) (E v) := by
  intro j z zO event df dy inj dq dh dk dα dβ clock graph gRead bRead inv tm
  obtain ⟨J,Jder,Jread⟩ :=
    c30rTod2_the_same_actual_spacetime_events_and_the_true_material_derivative_pay_their_whole_coordinate_transition
      X Y f O Oo z zO event df dy inj
  have geom (u v : SpaceTimeModel) : chartB g z u v=scale^2*chartB B (f z) (J u) (J v) := by
    rw [gRead,bRead,Jread,Jread]
    have eq : Y (f z)=X z := event zO
    rw [eq]
  obtain ⟨Q,A,E,Qd,read⟩ :=
    c30rTod2_the_true_four_dimensional_event_overlap_pays_the_same_native_rim_reader_and_its_actual_spatial_tangent_equivalence
      g B α β f O Oo h k q V Vo x xV clockScale clockShift scale τ₀ a₀ J
      Jder dq dh dk dα dβ zO clock graph geom inv tm
  exact ⟨J,Q,A,E,Jder,Qd,read⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_spacetime_events_and_the_true_material_derivative_pay_their_whole_coordinate_transition
#print axioms EMClassification.Tod4.c30rTod2_the_true_same_event_scaled_and_native_physical_writers_produce_both_measured_rim_frames_without_a_new_geometry_price
