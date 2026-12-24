import integration_tod3.RestActualOriginalGraphLapseEquation

/-! The original maximal-lapse Laplacian in its true physical
chart has principal coefficient h⁻¹ and the genuine contracted
connection drift. This registered nondivergence form is for
lapse regularity and the maximum principle, not a new equation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassLapseSpatialSecond (u : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3) : ℝ :=
  normCutSpatialPartial (fun y=>normCutSpatialPartial u y j) x i

def restMassPhysicalLapseDrift (h : SpatialCov2) (x : SpaceModel) (j : Ix3) : ℝ :=
  ∑ i : Ix3,(normCutSpatialPartial (fun y=>(h y)⁻¹ i j) x i+
    ∑ k : Ix3,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i*(h x)⁻¹ k j)

theorem rest_mass_actual_lapse_nondivergence_from_true_spatial_Levi_Civita
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (ih : ∀ i j,DifferentiableAt ℝ (fun y=>(h y)⁻¹ i j) x)
    (uu : ∀ j,DifferentiableAt ℝ (fun y=>normCutSpatialPartial u y j) x) :
    restMassNativeLapseLaplacian h u x =
      (∑ i : Ix3,∑ j : Ix3,(h x)⁻¹ i j*restMassLapseSpatialSecond u x i j)+
        ∑ j : Ix3,restMassPhysicalLapseDrift h x j*normCutSpatialPartial u x j := by
  have D (i : Ix3) :
      normCutSpatialPartial (fun y=>restMassNativeGradient h u y i) x i=
        ∑ j : Ix3,(normCutSpatialPartial (fun y=>(h y)⁻¹ i j) x i*normCutSpatialPartial u x j+
          (h x)⁻¹ i j*restMassLapseSpatialSecond u x i j) := by
    let q := fun j (y : SpaceModel)=>(h y)⁻¹ i j
    let U := fun j y=>normCutSpatialPartial u y j
    have H (j : Ix3) := (ih i j).hasFDerivAt.mul (uu j).hasFDerivAt
    have S := HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>H j)
    change HasFDerivAt (fun y=>restMassNativeGradient h u y i) _ x at S
    unfold normCutSpatialPartial restMassLapseSpatialSecond
    rw [S.fderiv]
    simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _=>by unfold normCutSpatialPartial; ring)
  unfold restMassNativeLapseLaplacian actualHorizontalIntrinsicDivergence restMassPhysicalLapseDrift
  simp_rw [D,restMassNativeGradient,Fin.sum_univ_three]
  ring

theorem rest_mass_actual_original_Lapse_equation_registered_principal_and_drift
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U)
    (e : Ix4→SpaceTimeModel) (en : e 0=W.normal (restTimeWrittenSlice τ x))
    (eS : ∀ i : Ix3,e i.succ 0=0)
    (ortho : ∀ i j,chartB W.metric (restTimeWrittenSlice τ x) (e i) (e j)=normDFrame i j) :
    let h := W.spatialMetric τ
    let N := W.spatialLapse τ
    let z := restTimeWrittenSlice τ x
    let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
      chartB W.metric z (chartCovariantVectorSlot W.metric W.normal z (e i.succ)) (e j.succ))
    (∑ i : Ix3,∑ j : Ix3,(h x)⁻¹ i j*restMassLapseSpatialSecond N x i j)+
        ∑ j : Ix3,restMassPhysicalLapseDrift h x j*normCutSpatialPartial N x j =
      restMassOriginalJacobiSource W.metric z e K*N x := by
  let O := (restTimeWrittenSlice τ) ⁻¹' U
  let h := W.spatialMetric τ
  let N := W.spatialLapse τ
  have oo : IsOpen O := W.O.preimage (rest_true_time_slice_continuous τ)
  have H := W.spatial_written_smooth τ
  have Di (i j : Ix3) : DifferentiableAt ℝ (fun y=>(h y)⁻¹ i j) x :=
    (((actualMatrix_inverse_coefficient_contDiffOn O h H.2
      (fun y hy=>(W.spatialMetric_positive_det τ y hy).ne') i j) x hx).contDiffAt
        (oo.mem_nhds hx)).differentiableAt (by simp)
  have DN := H.1.fderiv_of_isOpen oo (by simp : ∞+1≤∞)
  have Dj (j : Ix3) : DifferentiableAt ℝ (fun y=>normCutSpatialPartial N y j) x :=
    (((DN.clm_apply contDiffOn_const) x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)
  dsimp only
  rw [←rest_mass_actual_lapse_nondivergence_from_true_spatial_Levi_Civita h N x Di Dj]
  exact W.produces_original_maximal_lapse_equation τ hDim x hx e en eS ortho

#print axioms rest_mass_actual_lapse_nondivergence_from_true_spatial_Levi_Civita
#print axioms rest_mass_actual_original_Lapse_equation_registered_principal_and_drift
end
end EMClassification.Tod3.RestHarmonic
