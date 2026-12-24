import C30RSeatSpin.OriginalPhysicalTheSameMeasuredScaledNormalAndItsThreeLiteralGraphTangentsFixTheNativeNormalAngleR2

/-! A normalized annular metric is a constant positive multiple
of the pullback of the very same native metric. The actual
same-event overlap produces its isometric four-frame and the
common graph derivative in that frame, rather than attaching
an independently chosen observer or comparison clock. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private def c30rTod2LiteralPositiveReadUnit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (C : c≠0) : E≃L[ℝ]E where
  toFun := fun v=>c • v
  invFun := fun v=>c⁻¹ • v
  left_inv := fun v=>by
    change c⁻¹ • (c • v)=v
    rw [smul_smul,inv_mul_cancel₀ C,one_smul]
  right_inv := fun v=>by
    change c • (c⁻¹ • v)=v
    rw [smul_smul,mul_inv_cancel₀ C,one_smul]
  map_add' := fun u v=>smul_add c u v
  map_smul' := fun a v=>by simp only [RingHom.id_apply,smul_smul,mul_comm]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- One true scaled/material chart reads the very same native
physical event on a common open neighborhood. Its actual first
derivative, including the known constant metric unit, produces the
comparison reader and takes the observed graph tangent onto the
true native tangent in the same event. The scalar time relation is
differentiated in that exact open room. -/
theorem c30rTod2_the_literal_same_physical_open_overlap_supplies_the_measured_scaled_rim_reader_and_the_actual_native_tangential_relabeling
    (g B : Cov2) (α β : SpaceTimeModel→ℝ)
    (f : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (j k : SpaceModel→SpaceTimeModel) (q : SpaceModel→SpaceModel)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (X : x∈V)
    (clockScale clockShift scale : ℝ) (τ₀ : 0<clockScale) (a₀ : 0<scale)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Q : SpaceModel≃L[ℝ]SpaceModel)
    (dx : HasFDerivAt f J.toContinuousLinearMap (j x))
    (dq : HasFDerivAt q Q.toContinuousLinearMap x)
    (dj : DifferentiableAt ℝ j x) (dk : DifferentiableAt ℝ k (q x))
    (αd : DifferentiableAt ℝ α (j x)) (βd : DifferentiableAt ℝ β (f (j x)))
    (Jx : j x∈U)
    (clock : EqOn (β∘f) (fun y=>clockScale*α y+clockShift) U)
    (same : EqOn (f∘j) (k∘q) V)
    (metric : ∀ u v,chartB g (j x) u v=scale^2*chartB B (f (j x)) (J u) (J v))
    (inv : IsUnit (g (j x)).det) (temporal : 0<graphActualClockSquare g α (j x)) :
    ∃ (A : C30RTod2ActualScaledRimObservationReader B β (k (q x))) (E : SpaceModel≃L[ℝ]SpaceModel),
      A.g=g ∧ A.t=α ∧ A.x=j x ∧ A.η=scale*clockScale ∧
      (∀ v,A.I v=scale • J v) ∧ (∀ v,E v=scale • Q v) ∧
      ∀ v,A.I (fderiv ℝ j x v)=fderiv ℝ k (q x) (E v) := by
  have z : f (j x)=k (q x) := same X
  let I := J.trans (c30rTod2LiteralPositiveReadUnit SpaceTimeModel scale a₀.ne')
  let E := Q.trans (c30rTod2LiteralPositiveReadUnit SpaceModel scale a₀.ne')
  have IA (v : SpaceTimeModel) : I v=scale • J v := rfl
  have EA (v : SpaceModel) : E v=scale • Q v := rfl
  have βa : ∀ v,fderiv ℝ β (f (j x)) (J v)=clockScale*fderiv ℝ α (j x) v := by
    intro v
    have c : (β∘f)=ᶠ[𝓝 (j x)] (fun y=>clockScale*α y+clockShift) :=
      (Uo.eventually_mem Jx).mono (fun y Y=>clock Y)
    have a := (βd.hasFDerivAt.comp (j x) dx).fderiv
    have b := ((αd.hasFDerivAt.const_mul clockScale).add_const clockShift).fderiv
    have d := a.symm.trans (c.fderiv_eq.trans b)
    exact congrArg (fun M : SpaceTimeModel→L[ℝ]ℝ=>M v) d
  have first : ∀ v,J (fderiv ℝ j x v)=fderiv ℝ k (q x) (Q v) := by
    intro v
    have e : (f∘j)=ᶠ[𝓝 x] (k∘q) := (Vo.eventually_mem X).mono (fun y Y=>same Y)
    have a := (dx.comp x dj.hasFDerivAt).fderiv
    have b := (dk.hasFDerivAt.comp x dq).fderiv
    exact congrArg (fun R : SpaceModel→L[ℝ]SpaceTimeModel=>R v)
      (a.symm.trans (e.fderiv_eq.trans b))
  let A : C30RTod2ActualScaledRimObservationReader B β (k (q x)) :=
    ⟨g,α,j x,I,scale*clockScale,mul_pos a₀ τ₀,inv,temporal,
      fun u v=>by
        rw [IA,IA,←z]
        calc
          chartB g (j x) u v=scale^2*chartB B (f (j x)) (J u) (J v) := metric u v
          _ = _ := by simp only [map_smul,_root_.smul_apply,smul_eq_mul]; ring,
      fun v=>by
        rw [IA,←z,map_smul,smul_eq_mul,βa]
        ring⟩
  refine ⟨A,E,rfl,rfl,rfl,rfl,IA,EA,?_⟩
  intro v
  change I (fderiv ℝ j x v)=fderiv ℝ k (q x) (E v)
  rw [IA,EA,map_smul,first]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_literal_same_physical_open_overlap_supplies_the_measured_scaled_rim_reader_and_the_actual_native_tangential_relabeling

