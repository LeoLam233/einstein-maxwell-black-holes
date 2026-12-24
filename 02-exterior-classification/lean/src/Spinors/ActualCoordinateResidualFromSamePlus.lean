import integration_tod3.SpinActualNativeCoreScaledSystem
import integration_tod3.SpinActualMarkedGrowingRellichPacket
import integration_tod3.SpinActualFiniteCoreSmoothParallel

/-! The real residual in the exact written plus-equation is
paid by the same geometric plus-energy, before taking a
subsequence, in each genuine Cartesian cube. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12600000

theorem actual_normalized_scaled_coordinate_error_slot_square_le_same_plus_price
    (h : SpatialCov2) (x : SpaceModel) (R : Ix3→Spin) (w K : ℝ)
    (wB : |w|≤1) (K₀ : 0≤K) (i : Ix3) (a : SpinRealSlot)
    (coframe : ∀ k,|actualSpinCoframe (h x) k i|≤K) :
    (readSpinRealSlot (actualNativePlusCoordinateError h x (fun k=>w • R k) i) a)^2≤
      3*K^2*(∑ k : Ix3,sqSpin (R k)) := by
  rw [actual_native_plus_coordinate_error_read]
  have J := actual_real_linear_row_squared_control (fun k=>actualSpinCoframe (h x) k i)
    (fun k=>readSpinRealSlot (w • R k) a) K K₀ coframe
  have w2 : w^2≤1 := by
    have L := sq_le_sq.mpr (show |w|≤|(1:ℝ)| by simpa only [abs_one] using wB)
    simpa only [one_pow] using L
  have Rb (k : Ix3) : (readSpinRealSlot (w • R k) a)^2≤sqSpin (R k) := by
    have H := actual_real_spin_component_square_le_norm (w • R k) a
    rw [actual_true_sqSpin_real_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_right w2 (actual_sqSpin_nonneg _)).trans_eq (one_mul _))
  have B := Finset.sum_le_sum (s:=(Finset.univ : Finset Ix3)) (fun k _=>Rb k)
  norm_num at J
  exact J.trans (mul_le_mul_of_nonneg_left B (by positivity))

theorem actual_same_native_open_cube_residual_goes_to_zero
    (a b c L : ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (cover : actualSpaceCubeCL.symm '' actualClosedCube a b c L⊆O)
    (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy : ∀ y∈O,∀ i j,h y i j=h y j i)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ES : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) O)
    (z : ℕ→SpaceModel→Spin) (τ : ℕ→SpaceModel→ℝ) (w : ℕ→ℝ)
    (Z : ∀ n j,ContDiffOn ℝ ∞ (fun y=>z n y j) O)
    (T : ∀ n,ContDiffOn ℝ ∞ (τ n) O) (tp : ∀ n y,y∈O→0<τ n y)
    (w₀ : ∀ n,|w n|≤1) :
    let D := cubeCell a b c L
    let U := actualOpenSpinCube a b c L
    let q := fun n y=>w n • normalizedSpin (actualNativeRegSpinF (z n) (τ n) y) (z n y)
    let R := fun n y=>actualNativeNormalizedPlusJet h (z n) (τ n) y (E y)
    let e := fun n k j y=>let x := actualSpaceCubeCL.symm y;
      readSpinRealSlot (actualNativePlusCoordinateError h x (fun d=>w n • R n x d) k) j
    (∀ n,IntegrableOn (fun y=>∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i)) D cubeLebesgue) →
    Tendsto (fun n=>∫ y in D,∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i) ∂cubeLebesgue) atTop (𝓝 0) →
    (∀ n k j,MemLp (e n k j) 2 (cubeLebesgue.restrict D)) ∧
    (∀ k j,Tendsto (fun n=>∫ y in D,(e n k j y)^2 ∂cubeLebesgue) atTop (𝓝 0)) ∧
    ∀ n k j y,y∈U→
      chartDirectional (cubeCoordinate k) (fun v=>readSpinRealSlot (q n (actualSpaceCubeCL.symm v)) j) y=
        (∑ d,actualNativePlusRealRow h E k j d (actualSpaceCubeCL.symm y)*
          readSpinRealSlot (q n (actualSpaceCubeCL.symm y)) d)+e n k j y := by
  intro D U q R e RI RL
  let K := actualSpaceCubeCL.symm '' actualClosedCube a b c L
  have Kc : IsCompact K := (actual_closed_cartesian_cube_compact a b c L).image actualSpaceCubeCL.symm.continuous
  have Dc : D⊆actualClosedCube a b c L := actual_full_cell_sub_closed_cartesian_cube _ _ _ _
  have Um : (U : Set CubePoint)⊆actualClosedCube a b c L := fun x hx=>⟨⟨⟨hx.1.1.1.le,hx.1.1.2.le⟩,
    ⟨hx.1.2.1.le,hx.1.2.2.le⟩⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩
  have DO (y : CubePoint) (hy : y∈actualClosedCube a b c L) : actualSpaceCubeCL.symm y∈O :=
    cover ⟨y,hy,rfl⟩
  have Dm : MeasurableSet D := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  obtain ⟨B,B₀,Bb,_⟩ := actual_native_same_compact_connection_coefficients_get_one_uniform_price
    O Oo h E H sy po ES Kc cover
  have QS (n : ℕ) (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>q n y j) O :=
    contDiffOn_const.smul (actual_native_locally_normalized_spinor_smooth O (z n) (τ n) (Z n) (T n) (tp n) j)
  let Dq := fun n (j : SpinRealSlot) y=>readSpinRealSlot (q n y) j
  have DQS (n : ℕ) (j : SpinRealSlot) : ContDiffOn ℝ ∞ (Dq n j) O := by
    rcases j with ⟨i,b⟩
    cases b
    · exact Complex.reCLM.contDiff.comp_contDiffOn (QS n i)
    · exact Complex.imCLM.contDiff.comp_contDiffOn (QS n i)
  have row (n : ℕ) (k : Ix3) (j : SpinRealSlot) (y : CubePoint) (hy : y∈actualClosedCube a b c L) :
      normCutSpatialPartial (Dq n j) (actualSpaceCubeCL.symm y) k=
        (∑ d,actualNativePlusRealRow h E k j d (actualSpaceCubeCL.symm y)*Dq n d (actualSpaceCubeCL.symm y))+
        e n k j y := by
    let x := actualSpaceCubeCL.symm y
    have xd (i : Fin 2) : DifferentiableAt ℝ (fun t=>z n t i) x :=
      (((Z n i) x (DO y hy)).contDiffAt (Oo.mem_nhds (DO y hy))).differentiableAt (by simp)
    have τd : DifferentiableAt ℝ (τ n) x :=
      (((T n) x (DO y hy)).contDiffAt (Oo.mem_nhds (DO y hy))).differentiableAt (by simp)
    exact actual_native_same_recentered_normalized_spinor_cube_system h (z n) (τ n) x (E x) k j (w n)
      xd τd (tp n x (DO y hy)) (sy x (DO y hy)) (po x (DO y hy))
  have eC (n : ℕ) (k : Ix3) (j : SpinRealSlot) : ContinuousOn (e n k j) (actualClosedCube a b c L) := by
    have P : ContinuousOn (fun y=>normCutSpatialPartial (Dq n j) y k) O :=
      ((((DQS n j).fderiv_of_isOpen Oo (by simp : ∞+1≤∞)).clm_apply contDiffOn_const)).continuousOn
    have S : ContinuousOn (fun y=>∑ d,actualNativePlusRealRow h E k j d y*Dq n d y) O :=
      continuousOn_finsetSum _ fun d _=>(actual_native_plus_real_connection_rows_smooth
        O Oo h E H sy po ES k j d).continuousOn.mul (DQS n d).continuousOn
    refine ((P.sub S).comp actualSpaceCubeCL.symm.continuousOn DO).congr fun y hy=>?_ 
    simp only [Function.comp_apply,Pi.sub_apply,row n k j y hy]
    ring
  have I (n : ℕ) (k : Ix3) (j : SpinRealSlot) :
      IntegrableOn (fun y=>(e n k j y)^2) D cubeLebesgue :=
    ((eC n k j).pow 2).integrableOn_compact (actual_closed_cartesian_cube_compact a b c L) |>.mono_set Dc
  have bound (n : ℕ) (k : Ix3) (j : SpinRealSlot) :
      (∫ y in D,(e n k j y)^2 ∂cubeLebesgue)≤
        (3*B^2)*(∫ y in D,∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i) ∂cubeLebesgue) := by
    rw [←integral_const_mul]
    refine integral_mono_ae (I n k j) ((RI n).const_mul (3*B^2))
      ((ae_restrict_mem Dm).mono fun y hy=>?_ )
    exact actual_normalized_scaled_coordinate_error_slot_square_le_same_plus_price h (actualSpaceCubeCL.symm y)
      (R n (actualSpaceCubeCL.symm y)) (w n) B (w₀ n) B₀ k j (fun i=>Bb _ ⟨y,Dc hy,rfl⟩ i k)
  refine ⟨fun n k j=>?_,fun k j=>?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm ((eC n k j).mono Dc |>.aestronglyMeasurable Dm)).mpr
    simpa only [Real.norm_eq_abs,sq_abs,IntegrableOn] using I n k j
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using RL.const_mul (3*B^2))
      (Eventually.of_forall fun n=>integral_nonneg fun _=>sq_nonneg _) (Eventually.of_forall fun n=>bound n k j)
  · intro n k j y hy
    let x := actualSpaceCubeCL.symm y
    have Qd : DifferentiableAt ℝ (Dq n j) x :=
      (((DQS n j) x (DO y (Um hy))).contDiffAt (Oo.mem_nhds (DO y (Um hy)))).differentiableAt (by simp)
    have J := actual_native_spin_scalar_partial_transport (Dq n j) x k Qd
    rw [actualSpaceCubeCL.apply_symm_apply] at J
    exact J.trans (row n k j y (Um hy))

#print axioms actual_normalized_scaled_coordinate_error_slot_square_le_same_plus_price
#print axioms actual_same_native_open_cube_residual_goes_to_zero
end
end EMClassification.Tod3.SpinClifford
