import integration_tod3.SpinActualSpatialPhysicalDivergence
import integration_tod3.PairedFluxActualCutoffPhysicalStokes

/-! The possibly weak switched scalar divergence of C30R is an
actual intrinsic scalar density across genuine nonlinear chart
overlap. The same branch is selected on a tie in both charts.
No a.e. differentiation theorem for the maximum is required. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spatial_cotangent_chain_vector_pair
    (A : SpaceModel→ℝ) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (fd : DifferentiableAt ℝ F x) (ad : DifferentiableAt ℝ A (F x))
    (u : IsUnit (actualSpatialJacobian F x).det) :
    dot (fun i=>normCutSpatialPartial (A ∘ F) x i) (actualNativeSpatialVectorPull F V x)=
      dot (fun i=>normCutSpatialPartial A (F x) i) (V (F x)) := by
  let J := actualSpatialJacobian F x
  let W := actualNativeSpatialVectorPull F V x
  let p := fun i=>normCutSpatialPartial A (F x) i
  have Wread : J.mulVec W=V (F x) := by
    change J.mulVec ((J⁻¹).mulVec (V (F x)))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]
  have D (i : Ix3) : normCutSpatialPartial (A ∘ F) x i=∑ k : Ix3,J k i*p k :=
    actual_spatial_chart_directional_chain F A x fd ad i
  simp only [actual_native_spin_dot_as_sum,D]
  change (∑ i : Ix3,(∑ k : Ix3,J k i*p k)*W i)=∑ k : Ix3,p k*V (F x) k
  rw [←Wread]
  simp only [Finset.sum_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_spatial_switch_chain_vector_pair
    (A B : SpaceModel→ℝ) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (fd : DifferentiableAt ℝ F x)
    (ad : DifferentiableAt ℝ A (F x)) (bd : DifferentiableAt ℝ B (F x))
    (u : IsUnit (actualSpatialJacobian F x).det) :
    dot (actualNativeSwitchScalar (A ∘ F) (B ∘ F) x) (actualNativeSpatialVectorPull F V x)=
      dot (actualNativeSwitchScalar A B (F x)) (V (F x)) := by
  have a₁ : actualNativeSwitchScalar (A ∘ F) (B ∘ F) x=(fun i=>
      if B (F x)≤A (F x) then normCutSpatialPartial (A ∘ F) x i
      else normCutSpatialPartial (B ∘ F) x i) := rfl
  have a₂ : actualNativeSwitchScalar A B (F x)=(fun i=>
      if B (F x)≤A (F x) then normCutSpatialPartial A (F x) i
      else normCutSpatialPartial B (F x) i) := rfl
  rw [a₁,a₂]
  by_cases q : B (F x)≤A (F x)
  · simpa only [q,ite_true] using actual_spatial_cotangent_chain_vector_pair A F V x fd ad u
  · simpa only [q,ite_false] using actual_spatial_cotangent_chain_vector_pair B F V x fd bd u

theorem actual_intrinsic_divergence_with_actual_spatial_volume
    (h : SpatialCov2) (V : SpaceModel→Tangent) (x : SpaceModel)
    (hp : 0<(h x).det) (hd : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (vd : ∀ j,DifferentiableAt ℝ (fun y=>V y j) x) :
    actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h V) x=
      actualHorizontalChartDensity h x*actualHorizontalIntrinsicDivergence h V x := by
  have E := actualHorizontal_density_divergence_true h V x hp hd hs vd
  simp only [actualHorizontal_axes_same_as_intrinsic] at E
  exact E

theorem actual_native_switch_density_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 F x) (u : IsUnit (actualSpatialJacobian F x).det)
    (A B : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (ad : DifferentiableAt ℝ A (F x)) (bd : DifferentiableAt ℝ B (F x))
    (germ_positive : ∀ᶠ y in 𝓝 x,0≤(h (F y)).det)
    (old_pos : 0<(h (F x)).det)
    (old_diff : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) (F x))
    (old_sym : ∀ᶠ y in 𝓝 (F x),(h y).transpose=h y)
    (ed : ∀ j,DifferentiableAt ℝ (fun y=>E y j) (F x))
    (jd : ∀ j,DifferentiableAt ℝ (fun y=>J y j) (F x))
    (new_pos : 0<(actualNativeSpatialMetricPull h F x).det)
    (new_diff : ∀ i j,DifferentiableAt ℝ (fun y=>actualNativeSpatialMetricPull h F y i j) x)
    (new_sym : ∀ᶠ y in 𝓝 x,(actualNativeSpatialMetricPull h F y).transpose=actualNativeSpatialMetricPull h F y)
    (e'd : ∀ j,DifferentiableAt ℝ (fun y=>actualNativeSpatialVectorPull F E y j) x)
    (j'd : ∀ j,DifferentiableAt ℝ (fun y=>actualNativeSpatialVectorPull F J y j) x) :
    let g := actualNativeSpatialMetricPull h F
    actualHorizontalChartDensity g x*
      actualNativeSwitchIntrinsicDensity g (A ∘ F) (B ∘ F)
        (actualNativeSpatialVectorPull F E) (actualNativeSpatialVectorPull F J) x=
      |(fderiv ℝ F x).det| *
        (actualHorizontalChartDensity h (F x)*actualNativeSwitchIntrinsicDensity h A B E J (F x)) := by
  dsimp only
  let g := actualNativeSpatialMetricPull h F
  let N := |(fderiv ℝ F x).det|
  let a := actualHorizontalChartDensity h (F x)
  let b := actualHorizontalChartDensity g x
  let ep := actualNativeSpatialVectorPull F E
  let jp := actualNativeSpatialVectorPull F J
  have V : b=N*a := actual_native_spatial_same_volume_density h F x old_pos.le
  have da := (actualHorizontal_density_chart_partial h (F x) 0 old_pos old_diff).1
  have R (U : SpaceModel→Tangent) (d : ∀ i,DifferentiableAt ℝ (fun y=>U y i) (F x))
      (d' : ∀ i,DifferentiableAt ℝ (fun y=>actualNativeSpatialVectorPull F U y i) x) :
      b*actualHorizontalIntrinsicDivergence g (actualNativeSpatialVectorPull F U) x=
        N*(a*actualHorizontalIntrinsicDivergence h U (F x)) := by
    rw [←actual_intrinsic_divergence_with_actual_spatial_volume g _ x new_pos new_diff new_sym d',
      ←actual_intrinsic_divergence_with_actual_spatial_volume h U (F x) old_pos old_diff old_sym d]
    exact actual_native_physical_density_Divergence_rechart h F U x hf u.ne_zero germ_positive
      (fun i=>da.mul (d i))
  unfold actualNativeSwitchIntrinsicDensity
  rw [actual_spatial_switch_chain_vector_pair A B F E x (hf.differentiableAt (by decide)) ad bd u]
  let s := dot (actualNativeSwitchScalar A B (F x)) (E (F x))
  let m := max (A (F x)) (B (F x))
  change b*(s+m*actualHorizontalIntrinsicDivergence g ep x+actualHorizontalIntrinsicDivergence g jp x)=
    N*(a*(s+m*actualHorizontalIntrinsicDivergence h E (F x)+actualHorizontalIntrinsicDivergence h J (F x)))
  calc
    _=b*s+m*(b*actualHorizontalIntrinsicDivergence g ep x)+b*actualHorizontalIntrinsicDivergence g jp x := by ring
    _=_ := by rw [R E ed e'd,R J jd j'd,V]; ring

#print axioms actual_spatial_switch_chain_vector_pair
#print axioms actual_native_switch_density_rechart
end
end EMClassification.Tod3.SwitchedFlux

