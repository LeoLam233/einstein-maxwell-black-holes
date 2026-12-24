import integration_tod3.SpinActualCoordinateResidualFromSamePlus
import integration_tod3.SpinActualNativeCubeStrongMeasureRead
import integration_tod3.SpinActualRealToNativeParallelSpinor

/-! C30R's finite-core analytical step, without abstract compactness
inputs. The actual normalized mass and actual plus-energy in each
precompact cube supply their own Rellich packets, real residuals,
one common subsequence and true smooth parallel Spin(3) limits. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

theorem actual_atTop_real_zero_is_uniformly_bounded_above (f : ℕ→ℝ)
    (L : Tendsto f atTop (𝓝 0)) :
    ∃ K : ℝ,0≤K ∧ ∀ n,f n≤K := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (L.eventually_le_const (by norm_num : (0:ℝ)<1))
  let K := 1+∑ n∈Finset.range N,|f n|
  have s₀ : 0≤∑ n∈Finset.range N,|f n| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have K₁ : 1≤K := by dsimp [K]; linarith
  refine ⟨K,zero_le_one.trans K₁,?_⟩
  intro n
  by_cases k : N≤n
  · exact (hN n k).trans K₁
  · exact (le_abs_self _).trans ((Finset.single_le_sum (fun i _=>abs_nonneg (f i))
      (Finset.mem_range.mpr (lt_of_not_ge k))).trans (by dsimp [K]; linarith))

theorem actual_finite_native_normalized_tests_parallel_limit_from_same_plus
    {I : Type*} [Fintype I] (a b c L : I→ℝ) (L₀ : ∀ i,0<L i)
    (H : I→Set SpaceModel) (Ho : ∀ i,IsOpen (H i))
    (cover : ∀ i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)⊆H i)
    (h : I→SpatialCov2) (E : I→SpaceModel→Tangent)
    (hs : ∀ i j k,ContDiffOn ℝ ∞ (fun y=>h i y j k) (H i))
    (sy : ∀ i y,y∈H i→∀ j k,h i y j k=h i y k j)
    (po : ∀ i y,y∈H i→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h i y) v)
    (ES : ∀ i j,ContDiffOn ℝ ∞ (fun y=>E i y j) (H i))
    (z : I→ℕ→SpaceModel→Spin) (τ : I→ℕ→SpaceModel→ℝ) (w : ℕ→ℝ)
    (zs : ∀ i n j,ContDiffOn ℝ ∞ (fun y=>z i n y j) (H i))
    (ts : ∀ i n,ContDiffOn ℝ ∞ (τ i n) (H i)) (tp : ∀ i n y,y∈H i→0<τ i n y)
    (w₀ : ∀ n,|w n|≤1) (M : I→ℝ) (M₀ : ∀ i,0≤M i) :
    let D := fun i=>cubeCell (a i) (b i) (c i) (L i)
    let O := fun i=>actualOpenSpinCube (a i) (b i) (c i) (L i)
    let W := fun i=>actualSpaceCubeCL ⁻¹' (O i : Set CubePoint)
    let q := fun i n y=>w n • normalizedSpin (actualNativeRegSpinF (z i n) (τ i n) y) (z i n y)
    let R := fun i n y=>actualNativeNormalizedPlusJet (h i) (z i n) (τ i n) y (E i y)
    (∀ i n,(∫ y in D i,sqSpin (q i n (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤M i) →
    (∀ i n,IntegrableOn (fun y=>∑ k : Ix3,sqSpin (R i n (actualSpaceCubeCL.symm y) k)) (D i) cubeLebesgue) →
    (∀ i,Tendsto (fun n=>∫ y in D i,∑ k : Ix3,sqSpin (R i n (actualSpaceCubeCL.symm y) k) ∂cubeLebesgue)
      atTop (𝓝 0)) →
    ∃ s : ℕ→ℕ,StrictMono s ∧ ∃ Z : I→SpaceModel→Spin,∀ i,
      (∀ j,ContDiffOn ℝ ∞ (fun y=>Z i y j) (W i)) ∧
      (∀ k y,y∈W i→actualNativeSpinPartial k (Z i) y=actualNativePlusCoordinateLower (h i) y (E i y) k (Z i y)) ∧
      (∀ n j,IntegrableOn (fun y=>(readSpinRealSlot (q i (s n) y) j-
        readSpinRealSlot (Z i y) j)^2) (W i) volume) ∧
      (∀ j,Tendsto (fun n=>∫ y in W i,(readSpinRealSlot (q i (s n) y) j-
        readSpinRealSlot (Z i y) j)^2) atTop (𝓝 0)) := by
  intro D O W q R Mass EI EL
  let u := fun i n j y=>readSpinRealSlot (q i n (actualSpaceCubeCL.symm y)) j
  let A := fun i k j d y=>actualNativePlusRealRow (h i) (E i) k j d (actualSpaceCubeCL.symm y)
  let e := fun i n k j y=>let x := actualSpaceCubeCL.symm y;
    readSpinRealSlot (actualNativePlusCoordinateError (h i) x (fun d=>w n • R i n x d) k) j
  obtain ⟨B,BB,BE⟩ : ∃ B : I→ℝ,(∀ i,0≤B i) ∧
      ∀ i n,(∫ y in D i,∑ k : Ix3,sqSpin (R i n (actualSpaceCubeCL.symm y) k) ∂cubeLebesgue)≤B i := by
    choose B KB HB using (fun i=>actual_atTop_real_zero_is_uniformly_bounded_above _ (EL i))
    exact ⟨B,KB,HB⟩
  have packs (i : I) := actual_normalized_chart_full_cube_prices_produce_four_real_Rellich_packets
    (a i) (b i) (c i) (L i) (L₀ i) (H i) (Ho i) (cover i) (h i) (E i) (hs i)
    (sy i) (po i) (ES i) (z i) (τ i) w (zs i) (ts i) (tp i) w₀ (M i) (B i) (M₀ i) (BB i)
    (Mass i) (EI i) (BE i)
  choose H₂ P Pid using packs
  have residual (i : I) := actual_same_native_open_cube_residual_goes_to_zero
    (a i) (b i) (c i) (L i) (H i) (Ho i) (cover i) (h i) (E i) (hs i)
    (sy i) (po i) (ES i) (z i) (τ i) w (zs i) (ts i) (tp i) w₀ (EI i) (EL i)
  have inH (i : I) (y : CubePoint) (hy : y∈O i) : actualSpaceCubeCL.symm y∈H i := by
    apply cover i
    refine ⟨y,?_,rfl⟩
    exact ⟨⟨⟨hy.1.1.1.le,hy.1.1.2.le⟩,⟨hy.1.2.1.le,hy.1.2.2.le⟩⟩,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have AS (i : I) (k : Ix3) (j d : SpinRealSlot) : ContDiffOn ℝ ∞ (A i k j d) (O i) :=
    (actual_native_plus_real_connection_rows_smooth (H i) (Ho i) (h i) (E i)
      (hs i) (sy i) (po i) (ES i) k j d).comp actualSpaceCubeCL.symm.contDiff.contDiffOn (inH i)
  have us (i : I) (n : ℕ) (j : SpinRealSlot) : ContDiffOn ℝ ∞ (u i n j) (O i) := by
    have qS (d : Fin 2) : ContDiffOn ℝ ∞ (fun y=>q i n y d) (H i) :=
      contDiffOn_const.smul (actual_native_locally_normalized_spinor_smooth (H i) (z i n) (τ i n)
        (zs i n) (ts i n) (tp i n) d)
    rcases j with ⟨d,r⟩
    cases r
    · exact (Complex.reCLM.contDiff.comp_contDiffOn (qS d)).comp actualSpaceCubeCL.symm.contDiff.contDiffOn (inH i)
    · exact (Complex.imCLM.contDiff.comp_contDiffOn (qS d)).comp actualSpaceCubeCL.symm.contDiff.contDiffOn (inH i)
  obtain ⟨s,sm,z',out⟩ := actual_finite_cubes_same_sequence_strong_limit_solves_real_parallel_equations
    a b c L u P H₂ Pid A e (fun i=>(residual i).1) (fun i=>(residual i).2.1)
    AS us (fun i=>(residual i).2.2)
  let Z := fun i y=>actualSpinOfRealSlots (fun j=>z' i j (actualSpaceCubeCL y))
  refine ⟨s,sm,Z,fun i=>?_⟩
  have V := actual_native_plus_equation_from_same_four_real_parallel_rows (O i) (h i) (E i)
    (z' i) (fun j=>(out i j).1) (fun k j y hy=>(out i j).2.2.2 k y hy)
  have slot (j : SpinRealSlot) (y : SpaceModel) :
      readSpinRealSlot (Z i y) j=z' i j (actualSpaceCubeCL y) := actualSpinOfRealSlots_reads _ _
  have S (j : SpinRealSlot) := actual_strong_real_cube_limits_return_to_true_Cartesian_window (O i)
    (fun n y=>readSpinRealSlot (q i (s n) y) j) (z' i j) (out i j).2.1 (out i j).2.2.1
  exact ⟨V.1,(fun k y hy=>V.2 y hy k),fun n j=>by simpa only [slot] using (S j).1 n,
    fun j=>by simpa only [slot] using (S j).2⟩

#print axioms actual_atTop_real_zero_is_uniformly_bounded_above
#print axioms actual_finite_native_normalized_tests_parallel_limit_from_same_plus
end
end EMClassification.Tod3.SpinClifford
