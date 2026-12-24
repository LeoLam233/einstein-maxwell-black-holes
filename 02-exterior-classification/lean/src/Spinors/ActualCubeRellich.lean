import integration_tod3.SpinActualCubeMeshError

/-! Strong scalar L² compactness for a full fixed physical cube,
with the true unnormalized gradient functional. A single
subsequence converges in the full cube, including boundary cells. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
noncomputable section

theorem actual_cubeMesh_equal_fixed (a c e L h : ℝ) (n : ℕ) (eq : (n:ℝ)*h=L) :
    trueMeshCube a c e h n=cubeCell a c e L := by
  simp only [trueMeshCube,cubeCell,meshPoint,eq]

theorem actual_cube_reciprocal_mesh_scale (L G δ : ℝ)
    (Lp : 0<L) (Gp : 0≤G) (dp : 0<δ) :
    ∃ (n : ℕ) (h : ℝ),0<h ∧ (n:ℝ)*h=L ∧ (3/2)*h^2*G≤δ^2 := by
  let K := 2+G
  have kp : 0<K := by dsimp [K]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (L*K/δ)
  have zp : 0<L*K/δ := div_pos (mul_pos Lp kp) dp
  have np : 0<(n:ℝ) := zp.trans hn
  let h := L/n
  have hp : 0<h := div_pos Lp np
  have nEq : (n:ℝ)*h=L := by dsimp [h]; field_simp [np.ne']
  have ht : h*K<δ := by
    have H := (div_lt_iff₀ dp).mp hn
    have R : (L*K)/(n:ℝ)<δ := (div_lt_iff₀ np).mpr (by linarith only [H])
    simpa only [h,div_mul_eq_mul_div] using R
  have gk : (3/2)*G≤K^2 := by dsimp [K]; nlinarith [sq_nonneg G]
  have ht2 : (h*K)^2≤δ^2 := by
    have hu := mul_nonneg (sub_nonneg.mpr ht.le) (add_nonneg dp.le (mul_nonneg hp.le kp.le))
    nlinarith
  refine ⟨n,h,hp,nEq,?_⟩
  calc
    _ = h^2*((3/2)*G) := by ring
    _ ≤ h^2*K^2 := mul_le_mul_of_nonneg_left gk (sq_nonneg _)
    _ = (h*K)^2 := by ring
    _ ≤ _ := ht2

theorem actual_full_cube_strong_scalar_subsequence
    (a c e L : ℝ) (Lp : 0<L) (M G : ℝ) (Gp : 0≤G)
    (f fx fy fz : ℕ→ℝ→ℝ→ℝ→ℝ)
    (cf : ∀ j,Continuous (fun y : CubePoint=>f j y.1.1 y.1.2 y.2))
    (cx : ∀ j,Continuous (fun y : CubePoint=>fx j y.1.1 y.1.2 y.2))
    (cy : ∀ j,Continuous (fun y : CubePoint=>fy j y.1.1 y.1.2 y.2))
    (cz : ∀ j,Continuous (fun y : CubePoint=>fz j y.1.1 y.1.2 y.2))
    (dx : ∀ j x y z,HasDerivAt (fun t=>f j t y z) (fx j x y z) x)
    (dy : ∀ j x y z,HasDerivAt (fun t=>f j x t z) (fy j x y z) y)
    (dz : ∀ j x y z,HasDerivAt (fun t=>f j x y t) (fz j x y z) z)
    (u : ℕ→RealL2 (cubeLebesgue.restrict (cubeCell a c e L)))
    (repr : ∀ j,(fun y=>u j y)=ᵐ[cubeLebesgue.restrict (cubeCell a c e L)]
      (fun y=>f j y.1.1 y.1.2 y.2))
    (hb : ∀ j,‖u j‖≤M)
    (grad : ∀ j,
      (∫ y in cubeCell a c e L,(fx j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(fy j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(fz j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)≤G) :
    ∃ z : RealL2 (cubeLebesgue.restrict (cubeCell a c e L)),
      ∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 z) := by
  refine strong_subsequence_of_finite_approximants hb ?_
  intro δ dp
  obtain ⟨n,h,hp,nEq,price⟩ := actual_cube_reciprocal_mesh_scale L G δ Lp Gp dp
  have same := actual_cubeMesh_equal_fixed a c e L h n nEq
  let C := trueMeshCube a c e h n
  let μ := cubeLebesgue.restrict C
  have T : ∀ q : ℕ→RealL2 μ, (∀ j,(fun y=>q j y)=ᵐ[μ] (fun y=>f j y.1.1 y.1.2 y.2)) →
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

#print axioms actual_cube_reciprocal_mesh_scale
#print axioms actual_full_cube_strong_scalar_subsequence
end
end EMClassification.Tod3.SpinCompactness

