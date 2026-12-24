import integration_tod3.RestActualLapsePrincipalDrift

/-! Smoothness of the actual non-divergence operator coefficients
on a physical open spatial chart, obtained from the actual
positive determinant and the first jets of the same metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_lapse_principal_drift_same_chart_smooth
    (h : SpatialCov2) {O : Set SpaceModel} (o : IsOpen O)
    (hc : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (hd : ∀ y∈O,0<(h y).det) :
    (∀ i j,ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ i j) O) ∧
      ∀ j,ContDiffOn ℝ ∞ (fun y=>restMassPhysicalLapseDrift h y j) O := by
  have AC := actualMatrix_inverse_coefficient_contDiffOn O h hc (fun y hy=>(hd y hy).ne')
  have HC (i j k : Ix3) :
      ContDiffOn ℝ ∞ (fun y=>normCutSpatialPartial (fun z=>h z i j) y k) O :=
    ((hc i j).fderiv_of_isOpen o (by simp : ∞+1≤∞)).clm_apply contDiffOn_const
  have GC (k i j : Ix3) :
      ContDiffOn ℝ ∞
        (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k) O := by
    simp only [norm_original_true_spatial_Christoffel_axes]
    exact ContDiffOn.sum (fun l _=>((AC k l).mul
      (((HC j l i).add (HC i l j)).sub (HC i j l))).div_const 2)
  refine ⟨AC,fun j=>?_⟩
  unfold restMassPhysicalLapseDrift
  exact ContDiffOn.sum (fun i _=>(((AC i j).fderiv_of_isOpen o
    (by simp : ∞+1≤∞)).clm_apply contDiffOn_const).add
    (ContDiffOn.sum (fun k _=>(GC i i k).mul (AC k j))))

#print axioms rest_mass_actual_lapse_principal_drift_same_chart_smooth
end
end EMClassification.Tod3.RestHarmonic
