import integration_tod3.SpinActualCubePoincare
import integration_tod3.SpinActualCellLpProjection

/-! Actual finite-rank approximation on the entire coordinate
cube, with the optimized elementary Poincaré h² constant. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
noncomputable section

theorem actual_meshCube_finite (a c e h : ℝ) (n : ℕ) :
    IsFiniteMeasure (cubeLebesgue.restrict (trueMeshCube a c e h n)) := by
  constructor
  simp only [Measure.restrict_apply_univ,trueMeshCube,cubeLebesgue,Measure.prod_prod,Real.volume_Ioc]
  finiteness

theorem actual_meshCube_integrable_continuous (a c e h : ℝ) (n : ℕ)
    (u : CubePoint→ℝ) (hu : Continuous u) :
    Integrable u (cubeLebesgue.restrict (trueMeshCube a c e h n)) := by
  let μ := cubeLebesgue.restrict (trueMeshCube a c e h n)
  let _ : IsFiniteMeasure μ := actual_meshCube_finite a c e h n
  let K := (Icc a (meshPoint a h n) ×ˢ Icc c (meshPoint c h n)) ×ˢ Icc e (meshPoint e h n)
  have k : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have v : ∀ᵐ z ∂μ,z∈trueMeshCube a c e h n := ae_restrict_mem
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
  exact actual_integrable_near_compactSupport K k
    (v.mono (fun _ q=>⟨⟨Ioc_subset_Icc_self q.1.1,Ioc_subset_Icc_self q.1.2⟩,Ioc_subset_Icc_self q.2⟩)) u hu

theorem actual_mesh_restrict_cell (a c e h : ℝ) (h0 : 0<h) (n : ℕ) (i : CubeIndex n) :
    (cubeLebesgue.restrict (trueMeshCube a c e h n)).restrict (trueMeshCell a c e h i)=
      cubeLebesgue.restrict (trueMeshCell a c e h i) := by
  rw [Measure.restrict_restrict (actual_trueMeshCell_measurable a c e h n i)]
  congr 1
  apply Set.inter_eq_left.mpr
  rw [actual_trueMeshCube_cover a c e h h0 n]
  exact Set.subset_iUnion _ i

theorem actual_full_mesh_integral_add
    (a c e h : ℝ) (h0 : 0<h) (n : ℕ) (u : CubePoint→ℝ)
    (hu : Integrable u (cubeLebesgue.restrict (trueMeshCube a c e h n))) :
    (∑ k : CubeIndex n,∫ y in trueMeshCell a c e h k,u y ∂cubeLebesgue)=
      ∫ y in trueMeshCube a c e h n,u y ∂cubeLebesgue := by
  classical
  let μ := cubeLebesgue.restrict (trueMeshCube a c e h n)
  let cell := fun k : CubeIndex n=>trueMeshCell a c e h k
  have hM := actual_trueMeshCell_measurable a c e h n
  have ds := actual_trueMeshCube_disjoint a c e h h0 n
  have cv := actual_trueMeshCube_ae_partition a c e h h0 n cubeLebesgue
  have terms (k : CubeIndex n) : Integrable ((cell k).indicator u) μ := hu.indicator (hM k)
  have eq : (fun y=>∑ k,(cell k).indicator u y)=ᵐ[μ] u := by
    filter_upwards [cv] with y ⟨i,hi⟩
    rw [Finset.sum_eq_single i,Set.indicator_of_mem hi]
    · intro j _ ji
      exact Set.indicator_of_notMem (fun m=>Set.disjoint_left.mp (ds ji) m hi) _
    · exact fun h=>False.elim (h (Finset.mem_univ i))
  calc
    _ = ∑ k,∫ y,(cell k).indicator u y ∂μ := by
      apply Finset.sum_congr rfl; intro k _
      rw [integral_indicator (hM k)]
      change (∫ y,u y ∂cubeLebesgue.restrict (cell k))=(∫ y,u y ∂μ.restrict (cell k))
      rw [actual_mesh_restrict_cell a c e h h0 n k]
    _ = ∫ y,(∑ k,(cell k).indicator u y) ∂μ := (integral_finsetSum _ (fun k _=>terms k)).symm
    _ = _ := integral_congr_ae eq

set_option maxHeartbeats 650000 in
theorem actual_full_mesh_L2_approximation
    (a c e h : ℝ) (h0 : 0<h) (n : ℕ)
    (f fx fy fz : ℝ→ℝ→ℝ→ℝ)
    (cf : Continuous (fun y : CubePoint=>f y.1.1 y.1.2 y.2))
    (cx : Continuous (fun y : CubePoint=>fx y.1.1 y.1.2 y.2))
    (cy : Continuous (fun y : CubePoint=>fy y.1.1 y.1.2 y.2))
    (cz : Continuous (fun y : CubePoint=>fz y.1.1 y.1.2 y.2))
    (dx : ∀ x y z,HasDerivAt (fun t=>f t y z) (fx x y z) x)
    (dy : ∀ x y z,HasDerivAt (fun t=>f x t z) (fy x y z) y)
    (dz : ∀ x y z,HasDerivAt (fun t=>f x y t) (fz x y z) z)
    (u : RealL2 (cubeLebesgue.restrict (trueMeshCube a c e h n)))
    (hu : (fun y=>u y)=ᵐ[cubeLebesgue.restrict (trueMeshCube a c e h n)]
      (fun y=>f y.1.1 y.1.2 y.2)) :
    let μ := cubeLebesgue.restrict (trueMeshCube a c e h n)
    let C := trueMeshCube a c e h n
    let cell := fun i : CubeIndex n=>trueMeshCell a c e h i
    let hM := actual_trueMeshCell_measurable a c e h n
    let hF : ∀ i,μ (cell i)≠∞ := fun i=>
      haveI := actual_meshCube_finite a c e h n
      measure_ne_top μ (cell i)
    let m := fun i=>h⁻¹^3*(∫ y in cell i,f y.1.1 y.1.2 y.2 ∂cubeLebesgue)
    ‖u-actualCellStep cell hM hF m‖^2 ≤ (3/2)*h^2*
      ((∫ y in C,(fx y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fy y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fz y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)) := by
  dsimp only
  let μ := cubeLebesgue.restrict (trueMeshCube a c e h n)
  let _ : IsFiniteMeasure μ := actual_meshCube_finite a c e h n
  let S := trueMeshCube a c e h n
  let cell := fun i : CubeIndex n=>trueMeshCell a c e h i
  let p := fun y : CubePoint=>(fx y.1.1 y.1.2 y.2)^2
  let q := fun y : CubePoint=>(fy y.1.1 y.1.2 y.2)^2
  let r := fun y : CubePoint=>(fz y.1.1 y.1.2 y.2)^2
  let m := fun i : CubeIndex n=>h⁻¹^3*(∫ y in cell i,f y.1.1 y.1.2 y.2 ∂cubeLebesgue)
  have hM := actual_trueMeshCell_measurable a c e h n
  have hF (i : CubeIndex n) : μ (cell i)≠∞ := measure_ne_top μ (cell i)
  change ‖u-actualCellStep cell hM hF m‖^2≤(3/2)*h^2*
    ((∫ y in S,p y ∂cubeLebesgue)+(∫ y in S,q y ∂cubeLebesgue)+(∫ y in S,r y ∂cubeLebesgue))
  rw [actual_cellStep_full_partition_price cell hM hF
    (actual_trueMeshCube_ae_partition a c e h h0 n cubeLebesgue)
    (actual_trueMeshCube_disjoint a c e h h0 n) u m]
  have cellBound (i : CubeIndex n) :
      (∫ y in cell i,(u y-m i)^2 ∂μ) ≤ (3/2)*h^2*
        ((∫ y in cell i,p y ∂cubeLebesgue)+(∫ y in cell i,q y ∂cubeLebesgue)+
         (∫ y in cell i,r y ∂cubeLebesgue)) := by
    have q₀ : (fun y=>u y)=ᵐ[μ.restrict (cell i)] (fun y=>f y.1.1 y.1.2 y.2) :=
      ae_mono (Measure.restrict_le_self (μ:=μ)) hu
    have ae : (fun y=>(u y-m i)^2)=ᵐ[μ.restrict (cell i)]
        (fun y=>(f y.1.1 y.1.2 y.2-m i)^2) :=
      q₀.mono (fun y ey=>congrArg (fun s : ℝ=>(s-m i)^2) ey)
    rw [integral_congr_ae ae,actual_mesh_restrict_cell a c e h h0 n i]
    unfold m cell
    simp only [actual_cubeCell_measure_in_mesh]
    exact actual_cube_lebesgue_poincare _ _ _ h h0 f fx fy fz cf cx cy cz dx dy dz
  have ss := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cellBound i)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at ss
  rw [actual_full_mesh_integral_add a c e h h0 n p (actual_meshCube_integrable_continuous a c e h n p (cx.pow 2)),
    actual_full_mesh_integral_add a c e h h0 n q (actual_meshCube_integrable_continuous a c e h n q (cy.pow 2)),
    actual_full_mesh_integral_add a c e h h0 n r (actual_meshCube_integrable_continuous a c e h n r (cz.pow 2))] at ss
  exact ss

#print axioms actual_mesh_restrict_cell
#print axioms actual_full_mesh_integral_add
#print axioms actual_full_mesh_L2_approximation
end
end EMClassification.Tod3.SpinCompactness

