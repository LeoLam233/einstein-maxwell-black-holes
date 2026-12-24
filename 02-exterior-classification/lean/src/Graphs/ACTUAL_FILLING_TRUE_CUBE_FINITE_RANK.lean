import integration_tod3.SpinActualCubeRellich

/-! Uniform finite affine-rank approximation of all original
localized smooth heights at once. The mesh is selected from
the physical derivative energy and the target error alone. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open EMClassification.Tod3.SpinCompactness
open scoped Topology BigOperators ENNReal
noncomputable section

theorem actualFilling_uniform_true_cube_rank_for_every_height
    {I : Type*} (a c e L : ℝ) (L₀ : 0<L) (G : ℝ) (G₀ : 0≤G)
    (f fx fy fz : I→ℝ→ℝ→ℝ→ℝ)
    (cf : ∀ j,Continuous (fun y : CubePoint=>f j y.1.1 y.1.2 y.2))
    (cx : ∀ j,Continuous (fun y : CubePoint=>fx j y.1.1 y.1.2 y.2))
    (cy : ∀ j,Continuous (fun y : CubePoint=>fy j y.1.1 y.1.2 y.2))
    (cz : ∀ j,Continuous (fun y : CubePoint=>fz j y.1.1 y.1.2 y.2))
    (dx : ∀ j x y z,HasDerivAt (fun t=>f j t y z) (fx j x y z) x)
    (dy : ∀ j x y z,HasDerivAt (fun t=>f j x t z) (fy j x y z) y)
    (dz : ∀ j x y z,HasDerivAt (fun t=>f j x y t) (fz j x y z) z)
    (u : I→RealL2 (cubeLebesgue.restrict (cubeCell a c e L)))
    (repr : ∀ j,(fun y=>u j y)=ᵐ[cubeLebesgue.restrict (cubeCell a c e L)]
      (fun y=>f j y.1.1 y.1.2 y.2))
    (grad : ∀ j,
      (∫ y in cubeCell a c e L,(fx j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(fy j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(fz j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)≤G) :
    ∀ δ>0,∃ K : Submodule ℝ (RealL2 (cubeLebesgue.restrict (cubeCell a c e L))),
      ∃ _ : FiniteDimensional ℝ K,∀ j,∃ y : K,‖u j-(y:RealL2 _)‖≤δ := by
  intro δ dp
  obtain ⟨n,h,hp,nEq,price⟩ := actual_cube_reciprocal_mesh_scale L G δ L₀ G₀ dp
  have same := actual_cubeMesh_equal_fixed a c e L h n nEq
  let C := trueMeshCube a c e h n
  let μ := cubeLebesgue.restrict C
  have T : ∀ q : I→RealL2 μ, (∀ j,(fun y=>q j y)=ᵐ[μ] (fun y=>f j y.1.1 y.1.2 y.2)) →
      ∃ K : Submodule ℝ (RealL2 μ), ∃ _ : FiniteDimensional ℝ K,
      ∀ j,∃ y : K,‖q j-(y:RealL2 μ)‖≤δ := by
    intro q hq
    let _ : IsFiniteMeasure μ := actual_meshCube_finite a c e h n
    let cell := fun i : CubeIndex n=>trueMeshCell a c e h i
    let hm := actual_trueMeshCell_measurable a c e h n
    let hf : ∀ i, μ (cell i)≠∞ := fun i=>measure_ne_top μ (cell i)
    refine ⟨actualCellSpan cell hm hf,actual_cellSpan_finite cell hm hf,?_⟩
    intro j
    let m := fun i : CubeIndex n=>h⁻¹^3*(∫ y in cell i,f j y.1.1 y.1.2 y.2 ∂cubeLebesgue)
    let y := actualCellStep cell hm hf m
    refine ⟨⟨y,actual_cellStep_mem cell hm hf m⟩,?_⟩
    have hA := actual_full_mesh_L2_approximation a c e h hp n (f j) (fx j) (fy j) (fz j)
      (cf j) (cx j) (cy j) (cz j) (dx j) (dy j) (dz j) (q j) (hq j)
    have A : ‖q j-y‖^2 ≤ (3/2)*h^2*
      ((∫ y in C,(fx j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fy j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fz j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)) := hA
    have AB : ‖q j-y‖^2 ≤ δ^2 := A.trans (by
      unfold C
      rw [same]
      exact (mul_le_mul_of_nonneg_left (grad j) (by positivity)).trans price)
    change ‖q j-y‖≤δ
    by_contra! lower
    have U := mul_pos (sub_pos.mpr lower) (add_pos_of_nonneg_of_pos (norm_nonneg (q j-y)) dp)
    nlinarith only [AB,U]
  unfold μ C at T
  rw [same] at T
  exact T u repr

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_uniform_true_cube_rank_for_every_height
