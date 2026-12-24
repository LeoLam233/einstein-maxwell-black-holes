import C30RSeatSpin.OriginalPhysicalTheSameRealScaledRimTimeTransfersTheMeasuredNormalsToTheCoreUniformAngleWithoutAnotherTemporalHypothesis
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- The actual graph tangent has the true spatial projection as its
second slot. Any two unit normals of those same three directions
are equal up to time hand. No separately priced spatial Gram or
assumed normal equality is needed. -/
private theorem c30rTod2_two_actual_unit_normals_to_the_same_written_graph_are_equal_up_to_their_true_time_hand
    (B : Cov2) (p : SpaceTimeModel) (h : SpaceModel→ℝ) (x : SpaceModel)
    (hx : DifferentiableAt ℝ h x) (sy : (B p).transpose=B p) (inv : IsUnit (B p).det)
    (n m : SpaceTimeModel)
    (nn : chartB B p n n= -1) (mm : chartB B p m m= -1)
    (nt : ∀ v,chartB B p n (fderiv ℝ (actualGraphTiltedRepackImmersion h) x v)=0)
    (mt : ∀ v,chartB B p m (fderiv ℝ (actualGraphTiltedRepackImmersion h) x v)=0) :
    m=n ∨ m= -n := by
  let J := fderiv ℝ (actualGraphTiltedRepackImmersion h) x
  let e := actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
  let l (z : SpaceTimeModel) := (actualAxisRepack z).1-fderiv ℝ h x (actualAxisRepack z).2
  have diff (v : SpaceModel) : J v=actualAxisRepack.symm (fderiv ℝ h x v,v) :=
    actualGraph_same_tilted_repack_immersion_true_differential h x v hx
  have full (z : SpaceTimeModel) : l z • e+J (actualAxisRepack z).2=z := by
    apply actualAxisRepack.injective
    rw [map_add,map_smul,diff]
    simp only [e,l,ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change ((actualAxisRepack z).1-fderiv ℝ h x (actualAxisRepack z).2)*1+
        fderiv ℝ h x (actualAxisRepack z).2=(actualAxisRepack z).1
      ring
    · change ((actualAxisRepack z).1-fderiv ℝ h x (actualAxisRepack z).2) • (0:SpaceModel)+
        (actualAxisRepack z).2=(actualAxisRepack z).2
      rw [smul_zero,zero_add]
  have pair (u : SpaceTimeModel) (U : ∀ v,chartB B p u (J v)=0) (z : SpaceTimeModel) :
      chartB B p u z=l z*chartB B p u e := by
    calc
      chartB B p u z=chartB B p u (l z • e+J (actualAxisRepack z).2) :=
        congrArg (fun y=>chartB B p u y) (full z).symm
      _=_ := by rw [map_add,map_smul,U,add_zero,smul_eq_mul]
  have nz : chartB B p n e≠0 := by
    intro z
    have v := pair n nt n
    rw [nn,z,mul_zero] at v
    norm_num at v
  let a := chartB B p m e/chartB B p n e
  have same : m=a • n := by
    apply rest_mass_actual_written_metric_right_slot_nondegenerate B p m (a • n) inv
    intro z
    have sym (u v : SpaceTimeModel) : chartB B p u v=chartB B p v u :=
      c30rLead14_written_symm_of_same_matrix B p u v
        (fun i j=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i j) sy).symm)
    rw [sym z m,sym z (a • n),pair m mt z,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pair n nt z]
    unfold a
    field_simp [nz] <;> ring
  have sq : a^2=1 := by
    have e₀ := mm
    rw [same] at e₀
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,nn] at e₀
    nlinarith only [e₀]
  have zero : (a-1)*(a+1)=0 := by nlinarith only [sq]
  rcases mul_eq_zero.mp zero with h₁|h₂
  · left
    rw [same,show a=1 by linarith only [h₁],one_smul]
  · right
    rw [same,show a= -1 by linarith only [h₂],neg_one_smul]

/-- Genuine orthogonality to the measured room's tangent comes back
to the native normal of its literally identical physical graph.
The spatial derivative is the actual nonsingular overlap; an
orientation flip cannot change the absolute rim angle. -/
theorem c30rTod2_the_same_scaled_unit_normal_and_true_graph_transition_give_the_actual_native_normal_up_to_sign_and_exactly_its_rim_angle
    (B : Cov2) (β : SpaceTimeModel→ℝ) (h : SpaceModel→ℝ) (x : SpaceModel)
    (hx : DifferentiableAt ℝ h x) :
    let z := actualGraphTiltedRepackImmersion h x
    let V := actualGraphVerticalPhysicalSlope h
    let D := fderiv ℝ (actualGraphTiltedRepackImmersion h) x
    let N := stationaryGraphNormalCoord B V z
    ∀ (A : C30RTod2ActualScaledRimObservationReader B β z)
      (j : SpaceModel→L[ℝ]SpaceTimeModel) (R : SpaceModel≃L[ℝ]SpaceModel),
      (B z).transpose=B z → IsUnit (B z).det→0<stationaryGraphPressure B V z →
      (∀ v,A.I (j v)=D (R v)) →
      ∀ n : SpaceTimeModel,chartB A.g A.x n n= -1 →
        (∀ v,chartB A.g A.x n (j v)=0) →
        (A.I n=N ∨ A.I n= -N) ∧
          ∀ θ : SpaceTimeModel→ℝ,
            |chartB B z N (graphActualTemporalObserver B θ z)|=
              |chartB B z (A.I n) (graphActualTemporalObserver B θ z)| := by
  intro z V D N A j R sy dt P write n nn no
  obtain ⟨unit,_,ortho⟩ :=
    c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
      B h x hx sy dt P
  have un : chartB B z (A.I n) (A.I n)= -1 := (A.metric n n).symm.trans nn
  have orth (v : SpaceModel) : chartB B z (A.I n) (D v)=0 := by
    obtain ⟨a,rfl⟩ := R.surjective v
    rw [←write a,←A.metric n (j a)]
    exact no a
  have S := c30rTod2_two_actual_unit_normals_to_the_same_written_graph_are_equal_up_to_their_true_time_hand
    B z h x hx sy dt N (A.I n) unit un ortho orth
  refine ⟨S,?_⟩
  intro θ
  rcases S with e|e
  · rw [e]
  · rw [e,map_neg,ContinuousLinearMap.neg_apply,abs_neg]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_scaled_unit_normal_and_true_graph_transition_give_the_actual_native_normal_up_to_sign_and_exactly_its_rim_angle

