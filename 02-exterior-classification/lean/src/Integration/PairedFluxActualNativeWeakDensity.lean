import integration_tod3.PairedFluxActualCubeSwitchFaces
import integration_tod3.SpinActualNativeSpinCurrent

/-! The weak selected chart density has the original geometric
meaning. This identifies it despite a merely Lipschitz maximum;
differentiation of the volume density is always on smooth fields. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSwitchScalar (A B : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  fun i=>if B x≤A x then normCutSpatialPartial A x i else normCutSpatialPartial B x i

def actualNativeSwitchWeightedVector (h : SpatialCov2) (V : SpaceModel→Tangent)
    (i : Ix3) (y : CubePoint) : ℝ :=
  actualHorizontalChartDensity h (actualSpaceCubeCL.symm y)*V (actualSpaceCubeCL.symm y) i

theorem actual_native_spin_dot_as_sum (v w : Tangent) : dot v w=∑ i,v i*w i := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _=v 0*w 0+(v 1*w 1+v 2*w 2)
  ring

theorem actualCube_selected_density_same_native
    (h : SpatialCov2) (x : SpaceModel) (H : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (det : 0<(h x).det) (sy : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (A B : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hE : ∀ i,DifferentiableAt ℝ (fun y=>E y i) x)
    (hJ : ∀ i,DifferentiableAt ℝ (fun y=>J y i) x) :
    let L := actualSpaceCubeCL
    (∑ i,actualCubeSwitchAxisDensity (A ∘ L.symm) (B ∘ L.symm)
      (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) i (L x))=
      actualHorizontalChartDensity h x*
        (dot (actualNativeSwitchScalar A B x) (E x)+
          max (A x) (B x)*actualHorizontalIntrinsicDivergence h E x+
          actualHorizontalIntrinsicDivergence h J x) := by
  dsimp only
  let L := actualSpaceCubeCL
  let ρ := actualHorizontalChartDensity h
  let q := actualNativeSwitchScalar A B x
  have ρd := (actualHorizontal_density_chart_partial h x 0 det H).1
  have P (i : Ix3) : actualCubeSwitchAxisDensity (A ∘ L.symm) (B ∘ L.symm)
      (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) i (L x)=
      ρ x*(q i*E x i)+max (A x) (B x)*normCutSpatialPartial (fun y=>ρ y*E y i) x i+
        normCutSpatialPartial (fun y=>ρ y*J y i) x i := by
    unfold actualCubeSwitchAxisDensity actualNativeSwitchWeightedVector
    simp only [Function.comp_def,L,actualSpaceCubeCL.symm_apply_apply]
    rw [actual_native_spin_scalar_partial_transport A x i hA,
      actual_native_spin_scalar_partial_transport B x i hB,
      actual_native_spin_scalar_partial_transport (fun y=>ρ y*E y i) x i (ρd.mul (hE i)),
      actual_native_spin_scalar_partial_transport (fun y=>ρ y*J y i) x i (ρd.mul (hJ i))]
    by_cases Lb : B x≤A x
    · simp only [q,actualNativeSwitchScalar,Lb,ite_true]
      ring
    · simp only [q,actualNativeSwitchScalar,Lb,ite_false]
      ring
  have Ediv := actualHorizontal_density_divergence_true h E x det H sy hE
  have Jdiv := actualHorizontal_density_divergence_true h J x det H sy hJ
  simp only [actualHorizontal_axes_same_as_intrinsic] at Ediv Jdiv
  change (∑ i,normCutSpatialPartial (fun y=>ρ y*E y i) x i)=_ at Ediv
  change (∑ i,normCutSpatialPartial (fun y=>ρ y*J y i) x i)=_ at Jdiv
  change (∑ i,actualCubeSwitchAxisDensity (A ∘ L.symm) (B ∘ L.symm)
    (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) i (L x))=_
  simp only [P,Finset.sum_add_distrib,←Finset.mul_sum,Ediv,Jdiv,←actual_native_spin_dot_as_sum]
  ring

end
end EMClassification.Tod3.SwitchedFlux
#print axioms EMClassification.Tod3.SwitchedFlux.actualCube_selected_density_same_native
