import integration_tod3.PairedFluxActualHorizontalGaussSlot
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry SwitchedFlux Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

theorem kn_actual_contracted_horizontal_connection_trace_with_a_genuine_nonlinear_normal_quotient_map
    (h : SpatialCov2) (X c : SpaceModel→V3) (σ : SpaceTimeModel→SpaceModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (dσ:DifferentiableAt ℝ σ x)
    (normal : h (σ x)=1)
    (hN : ∀ u v,normCutIntrinsicGamma h (σ x) u v=0)
    (hV : ∀ i,fderiv ℝ σ x (e i x)=endUnitAxis i)
    (hG : ∀ i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) (σ x))
    (hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) (σ x))
    (hP : ∀ i j k,fderiv ℝ (P i j k) x=fderiv ℝ (fun z=>actualHorizontalSpatialGammaSlots h i j k (σ z)+
      horizontalContorsionSlot (X (σ z)) (c (σ z)) i j k) x) :
    actualHorizontalConnectionTraceDer P e x=
      actualHorizontalIntrinsicScalar h (σ x)+2*actualHorizontalIntrinsicDivergence h
        (fun y=>cross3 (X y) (c y)) (σ x) := by
  let C := fun i j k z=>horizontalContorsionSlot (X z) (c z) i j k
  let Q := actualHorizontalSpatialGammaSlots h
  let y := σ x
  have dQ (i j k : Ix3) : DifferentiableAt ℝ (Q i j k) y := by
    let π : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
    exact π.differentiableAt.comp y (hG i j)
  have E (i j k a : Ix3) : fderiv ℝ (P i j k) x (e a x)=
      normCutSpatialPartial (Q i j k) y a+normCutSpatialPartial (C i j k) y a := by
    rw [hP i j k]
    have L := ((dQ i j k).hasFDerivAt.add (hC i j k).hasFDerivAt).comp x dσ.hasFDerivAt
    change HasFDerivAt (fun z=>Q i j k (σ z)+C i j k (σ z))
      ((fderiv ℝ (Q i j k) y+fderiv ℝ (C i j k) y).comp (fderiv ℝ σ x)) x at L
    rw [L.fderiv,ContinuousLinearMap.comp_apply,_root_.add_apply,hV]
    rfl
  have hVZ : actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) y=
      ∑ i : Ix3,normCutSpatialPartial (fun z=>cross3 (X z) (c z) i) y i := by
    have Z (i j : Ix3) : normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) i=0 := by
      rw [show normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)=0 from hN _ _]
      rfl
    simp only [actualHorizontalIntrinsicDivergence,Z,zero_mul,Finset.sum_const_zero,add_zero]
  rw [show actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (σ x)=_ from hVZ]
  simp only [actualHorizontalConnectionTraceDer,E]
  rw [actualHorizontal_intrinsic_scalar_at_normal_coordinates h (σ x) normal hN hG,
    ←actualHorizontal_contorsion_derivative_trace X c y hC]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Q,C]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_contracted_horizontal_connection_trace_with_a_genuine_nonlinear_normal_quotient_map
