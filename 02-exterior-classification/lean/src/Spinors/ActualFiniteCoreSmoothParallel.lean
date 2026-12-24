import integration_tod3.SpinActualOpenAndFullPhysicalCubes
import integration_tod3.SpinActualWholeCubeParallelRepresentative
import integration_tod3.SpinActualMarkedGrowingRellichPacket

/-! Combine the full-cell strong subsequence of the same tests with
the OPEN cube tested connection, in the exactly same volume.
The output is one common subsequence and honest smooth parallel
representatives of all its real components, over the entire cover. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

def actualOpenSpinCube (a c e L : ℝ) : Opens CubePoint :=
  ⟨actualOpenCube a c e L,(isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo⟩

theorem actual_memLp_and_convergence_same_measure
    {μ ν : Measure CubePoint} (same : μ=ν) (u : ℕ→CubePoint→ℝ)
    (U : ∀ n,MemLp (u n) 2 μ) (z : Lp ℝ 2 μ)
    (H : Tendsto (fun n=>(U n).toLp (u n)) atTop (𝓝 z)) :
    ∃ (V : ∀ n,MemLp (u n) 2 ν) (q : Lp ℝ 2 ν),
      Tendsto (fun n=>(V n).toLp (u n)) atTop (𝓝 q) := by
  subst ν
  exact ⟨U,z,H⟩

theorem actual_strong_real_L2_to_integrated_squared_difference
    {μ : Measure CubePoint} (u : ℕ→CubePoint→ℝ) (U : ∀ n,MemLp (u n) 2 μ)
    (z : Lp ℝ 2 μ) (Z : CubePoint→ℝ) (Q : Z=ᵐ[μ] z)
    (h : Tendsto (fun n=>(U n).toLp (u n)) atTop (𝓝 z)) :
    (∀ n,Integrable (fun y=>(u n y-Z y)^2) μ) ∧
    Tendsto (fun n=>∫ y,(u n y-Z y)^2 ∂μ) atTop (𝓝 0) := by
  let p := fun n=>(U n).toLp (u n)
  have Hz : MemLp (fun y=>z y) 2 μ := Lp.memLp z
  let QL : MemLp Z 2 μ := (memLp_congr_ae Q).mpr Hz
  have L (n : ℕ) : Integrable (fun y=>(u n y-Z y)^2) μ := by
    have H := (U n).sub QL
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).1 H
  have V (n : ℕ) : ‖p n-z‖^2=∫ y,(u n y-Z y)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (p n) z,MemLp.coeFn_toLp (U n),Q] with y a b c
    change p n y=u n y at b
    rw [a]
    change inner ℝ (p n y-z y) (p n y-z y)=(u n y-Z y)^2
    rw [b,←c,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have Ls : Tendsto (fun n=>‖p n-z‖^2) atTop (𝓝 ((0:ℝ)^2)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  refine ⟨L,?_ ⟩
  simpa only [show (0:ℝ)^2=0 by norm_num,V] using Ls

theorem actual_finite_cubes_same_sequence_strong_limit_solves_real_parallel_equations
    {I J : Type*} [Fintype I] [Fintype J] (a c e L : I→ℝ)
    (u : I→ℕ→J→CubePoint→ℝ)
    (P : ∀ i,J→ActualWrittenCubeSequence (a i) (c i) (e i) (L i))
    (U : ∀ i n j,MemLp (u i n j) 2 (cubeLebesgue.restrict (cubeCell (a i) (c i) (e i) (L i))))
    (read : ∀ i n j,(P i j).u n=(U i n j).toLp (u i n j))
    (A : I→Fin 3→J→J→CubePoint→ℝ)
    (E : I→ℕ→Fin 3→J→CubePoint→ℝ)
    (E2 : ∀ i n k j,MemLp (E i n k j) 2 (cubeLebesgue.restrict (cubeCell (a i) (c i) (e i) (L i))))
    (decay : ∀ i k j,Tendsto (fun n=>
      ∫ y in cubeCell (a i) (c i) (e i) (L i),(E i n k j y)^2 ∂cubeLebesgue) atTop (𝓝 0))
    (AS : ∀ i k b d,ContDiffOn ℝ ∞ (A i k b d) (actualOpenSpinCube (a i) (c i) (e i) (L i)))
    (us : ∀ i n j,ContDiffOn ℝ ∞ (u i n j) (actualOpenSpinCube (a i) (c i) (e i) (L i)))
    (eqn : ∀ i n k j y,y∈actualOpenSpinCube (a i) (c i) (e i) (L i)→
      chartDirectional (cubeCoordinate k) (u i n j) y=∑ b,A i k j b y*u i n b y+E i n k j y) :
    ∃ s : ℕ→ℕ,StrictMono s ∧
      ∃ q : I→J→CubePoint→ℝ,∀ i j,
        let O := actualOpenSpinCube (a i) (c i) (e i) (L i)
        ContDiffOn ℝ ∞ (q i j) O ∧
        (∀ n,IntegrableOn (fun y=>(u i (s n) j y-q i j y)^2) O cubeLebesgue) ∧
        Tendsto (fun n=>∫ y in O,(u i (s n) j y-q i j y)^2 ∂cubeLebesgue) atTop (𝓝 0) ∧
        ∀ k y,y∈O→chartDirectional (cubeCoordinate k) (q i j) y=∑ b,A i k j b y*q i b y := by
  obtain ⟨s,sm,z,Z⟩ := actual_one_subsequence_all_real_components_on_finite_cube_cover a c e L P
  have obtainInput (i : I) (j : J) :
      Tendsto (fun n=>(U i (s n) j).toLp (u i (s n) j)) atTop (𝓝 (z i j)) := by
    have h := Z i j
    simpa only [Function.comp_def,read] using h
  have B (i : I) :
      let O := actualOpenSpinCube (a i) (c i) (e i) (L i)
      ∃ q : J→CubePoint→ℝ,∀ j,ContDiffOn ℝ ∞ (q j) O ∧
      (∀ n,IntegrableOn (fun y=>(u i (s n) j y-q j y)^2) O cubeLebesgue) ∧
      Tendsto (fun n=>∫ y in O,(u i (s n) j y-q j y)^2 ∂cubeLebesgue) atTop (𝓝 0) ∧
      ∀ k y,y∈O→chartDirectional (cubeCoordinate k) (q j) y=∑ b,A i k j b y*q b y := by
    intro O
    have same : cubeLebesgue.restrict O=cubeLebesgue.restrict (cubeCell (a i) (c i) (e i) (L i)) :=
      actual_open_cartesian_cube_same_full_cell_volume _ _ _ _
    choose V Q lim using fun j=>actual_memLp_and_convergence_same_measure same.symm
      (fun n=>u i (s n) j) (fun n=>U i (s n) j) (z i j) (obtainInput i j)
    have EE (n : ℕ) (k : Fin 3) (a : J) :
        MemLp (E i (s n) k a) 2 (cubeLebesgue.restrict O) := same.symm ▸ E2 i (s n) k a
    have el (k : Fin 3) (j : J) :
        Tendsto (fun n=>∫ y in O,(E i (s n) k j y)^2 ∂cubeLebesgue) atTop (𝓝 0) := by
      rw [same]
      exact (decay i k j).comp sm.tendsto_atTop
    have pl (y : CubePoint) (hy : y∈O) :=
      actual_cube_smooth_connection_sequence_has_own_smooth_parallel_limit hy (A i) (AS i)
        (fun n=>u i (s n)) (fun n=>us i (s n)) (fun n j=>V j n) Q lim
        (fun n=>E i (s n)) EE el (fun n=>eqn i (s n))
    obtain ⟨q,S,Qa,Par⟩ := actual_one_cube_common_weak_parallel_representative O
      (fun j y=>Q j y) (A i) pl
    refine ⟨q,fun j=>?_⟩
    have t := actual_strong_real_L2_to_integrated_squared_difference
      (fun n=>u i (s n) j) (V j) (Q j) (q j) (Qa j) (lim j)
    exact ⟨S j,t.1,t.2,fun k=>Par k j⟩
  choose P' hP using B
  exact ⟨s,sm,P',hP⟩

#print axioms actual_strong_real_L2_to_integrated_squared_difference
#print axioms actual_finite_cubes_same_sequence_strong_limit_solves_real_parallel_equations
end
end EMClassification.Tod3.SpinWeak
