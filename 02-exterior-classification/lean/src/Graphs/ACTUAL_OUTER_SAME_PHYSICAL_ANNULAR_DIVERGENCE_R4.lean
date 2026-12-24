import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_PRESSURE_ANNULAR_DILATION_R2

open Set Filter Function Matrix
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinWeak
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The rescaled divergence is literally ρ² times the same
unscaled divergence. Thus each chosen annulus carries the
same equation and the same height, not a newly solved graph. -/
theorem actualOuter_same_pressure_divergence_magnifies_exactly
    (γ : SpatialCov2) (Λ σ u : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (z y : SpaceModel) (ρ : ℝ) (ρ0 : ρ≠0) :
    let P := restScaledAnnularMap z ρ
    let u' := restScaledAnnularCentered u z ρ
    let a := fun x i=>actualOuterNativePressureRow (γ x) (Λ x) (σ x) (θ x)
      (fun j=>normCutSpatialPartial u x j) i
    let a' := fun x i=>actualOuterNativePressureRow (γ (P x)) (Λ (P x)/ρ) (σ (P x))
      (ρ • θ (P x)) (fun j=>normCutSpatialPartial u' x j) i
    (∀ᶠ x in 𝓝 (P y),DifferentiableAt ℝ u x) →
    (∀ i,DifferentiableAt ℝ (fun x=>a x i) (P y)) →
    (∑ i : Ix3,normCutSpatialPartial (fun x=>a' x i) y i)=
      ρ^2*(∑ i : Ix3,normCutSpatialPartial (fun x=>a x i) (P y) i) := by
  intro P u' a a' U rD
  have P0 := rest_actual_scaled_annular_map_hasFDerivAt z y ρ
  have PU := P0.continuousAt.tendsto.eventually U
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have localEq : (fun x=>a' x i)=ᶠ[𝓝 y](fun x=>ρ*a (P x) i) :=
    PU.mono (fun x X=>actualOuter_same_pressure_scaled_native_height_row γ Λ σ u θ z x ρ ρ0 X i)
  have d := (rD i).hasFDerivAt.comp y P0
  change HasFDerivAt (fun x=>a (P x) i) _ y at d
  have D := (d.const_mul ρ).fderiv
  unfold normCutSpatialPartial
  rw [localEq.fderiv_eq,D]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_eq_mul]
  ring

/-- At zero slope the harmonic-time density term cancels before
taking any estimate. The remaining true source is the product
of the raised original shift with the derivative of its own
zero-slope pressure multiplier. -/
theorem actualOuter_same_pressure_zero_height_true_source
    (γ : SpatialCov2) (Λ σ : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) :
    let A := fun y i=>Real.sqrt (γ y).det*((γ y)⁻¹ *ᵥ θ y) i
    let k := fun y=>σ y/Real.sqrt (1-actualOuterNativePressureNormSquare (γ y) (Λ y) (σ y) (θ y) 0)
    (∀ i,DifferentiableAt ℝ (fun y=>A y i) x) →
    DifferentiableAt ℝ k x →
    (∑ i : Ix3,normCutSpatialPartial (fun y=>A y i) x i)=0 →
    (∑ i : Ix3,normCutSpatialPartial
      (fun y=>actualOuterNativePressureRow (γ y) (Λ y) (σ y) (θ y) 0 i) x i)=
      ∑ i : Ix3,A x i*normCutSpatialPartial k x i := by
  intro A k AD kD div
  have row (i : Ix3) : (fun y=>actualOuterNativePressureRow (γ y) (Λ y) (σ y) (θ y) 0 i)
      =(fun y=>k y*A y i) := by
    funext y
    unfold actualOuterNativePressureRow k A
    rw [zero_add]
    ring
  have calc' (i : Ix3) :
      normCutSpatialPartial (fun y=>k y*A y i) x i=
        A x i*normCutSpatialPartial k x i+k x*normCutSpatialPartial (fun y=>A y i) x i := by
    change (fderiv ℝ (fun y=>k y*A y i) x) (endUnitAxis i)=_
    have D := (kD.hasFDerivAt.mul (AD i).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>k y*A y i) x=_ at D
    rw [D]
    simp only [normCutSpatialPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  simp_rw [row,calc',Finset.sum_add_distrib,←Finset.mul_sum,div,mul_zero,add_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_pressure_divergence_magnifies_exactly
#print axioms EMClassification.Tod4.actualOuter_same_pressure_zero_height_true_source