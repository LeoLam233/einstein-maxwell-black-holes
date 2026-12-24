import integration_tod3.SpinActualPeriodCellPoincare
import integration_tod3.SpinActualNativeFullCubeRellichRegistration
import integration_tod3.SpinActualCompactPlusConnectionCoefficients
import integration_tod3.SpinActualNativeCoreScaledSystem

/-! With the actual normalized mass and the actual plus-energy
on one precompact chart, register each spin component in the
same full-cube Rellich theorem. Both terms are the original
spinor and its genuine normalized gradient. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinRegularization SpinWeak
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000

theorem actual_native_locally_normalized_spinor_smooth
    (O : Set SpaceModel) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (Z : ∀ j,ContDiffOn ℝ ∞ (fun y=>z y j) O)
    (T : ContDiffOn ℝ ∞ τ O) (tp : ∀ y∈O,0<τ y)
    (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y) a) O := by
  let f₀ := actualNativeRegSpinF z τ
  have H : ContDiffOn ℝ ∞ (fun y=>sqSpin (z y)) O := actual_native_hRe_components_smooth O z z Z Z
  have G : ContDiffOn ℝ ∞ f₀ O := by
    have p (y : SpaceModel) (hy : y∈O) : 0<sqSpin (z y)+(τ y)^2 :=
      add_pos_of_nonneg_of_pos (actual_sqSpin_nonneg _) (sq_pos_of_pos (tp y hy))
    exact (((H.add (T.pow 2)).sqrt (fun y hy=>(p y hy).ne')).sqrt
      (fun y hy=>(Real.sqrt_pos.mpr (p y hy)).ne'))
  have R : ContDiffOn ℝ ∞ (fun y=>(f₀ y)⁻¹) O :=
    G.inv (fun y hy=>(source_f_positive (actual_sqSpin_nonneg _) (tp y hy)).ne')
  have S : ContDiffOn ℝ ∞ (fun y=>(f₀ y)⁻¹ • z y a) O := R.smul (Z a)
  simpa only [normalizedSpin,one_div,Pi.smul_apply,Complex.real_smul,smul_eq_mul,f₀] using S

theorem actual_normalized_chart_full_cube_prices_produce_four_real_Rellich_packets
    (a c e L : ℝ) (Lp : 0<L) (O : Set SpaceModel) (Oo : IsOpen O)
    (cover : actualSpaceCubeCL.symm '' actualClosedCube a c e L⊆O)
    (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy : ∀ y∈O,∀ i j,h y i j=h y j i)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ES : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) O)
    (z : ℕ→SpaceModel→Spin) (τ : ℕ→SpaceModel→ℝ) (w : ℕ→ℝ)
    (Z : ∀ n j,ContDiffOn ℝ ∞ (fun y=>z n y j) O)
    (T : ∀ n,ContDiffOn ℝ ∞ (τ n) O) (tp : ∀ n y,y∈O→0<τ n y)
    (w₀ : ∀ n,|w n|≤1) (M G : ℝ) (M₀ : 0≤M) (G₀ : 0≤G)
    (mass :
      let q := fun n y=>w n • normalizedSpin (actualNativeRegSpinF (z n) (τ n) y) (z n y)
      ∀ n,(∫ y in cubeCell a c e L,sqSpin (q n (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤M)
    (energyI :
      let R := fun n y=>actualNativeNormalizedPlusJet h (z n) (τ n) y (E y)
      ∀ n,IntegrableOn (fun y=>∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i))
        (cubeCell a c e L) cubeLebesgue)
    (energy :
      let R := fun n y=>actualNativeNormalizedPlusJet h (z n) (τ n) y (E y)
      ∀ n,(∫ y in cubeCell a c e L,∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i) ∂cubeLebesgue)≤G) :
    let q := fun n y=>w n • normalizedSpin (actualNativeRegSpinF (z n) (τ n) y) (z n y)
    ∃ (U : ∀ n j,MemLp (fun y=>readSpinRealSlot (q n (actualSpaceCubeCL.symm y)) j) 2
      (cubeLebesgue.restrict (cubeCell a c e L))) (P : SpinRealSlot→ActualWrittenCubeSequence a c e L),
      ∀ n j,(P j).u n=(U n j).toLp _ := by
  intro q
  let q₀ := fun n y=>normalizedSpin (actualNativeRegSpinF (z n) (τ n) y) (z n y)
  let R := fun n y=>actualNativeNormalizedPlusJet h (z n) (τ n) y (E y)
  let K := actualSpaceCubeCL.symm '' actualClosedCube a c e L
  let D := cubeCell a c e L
  let μ := cubeLebesgue.restrict D
  have Dc : IsCompact (actualClosedCube a c e L) := actual_closed_cartesian_cube_compact a c e L
  have Kc : IsCompact K := Dc.image actualSpaceCubeCL.symm.continuous
  have Dm : MeasurableSet D := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have DK : D⊆actualClosedCube a c e L := actual_full_cell_sub_closed_cartesian_cube _ _ _ _
  have TK : ∀ y∈actualClosedCube a c e L,actualSpaceCubeCL.symm y∈K := fun y hy=>⟨y,hy,rfl⟩
  obtain ⟨B,B₀,Bf,Ba⟩ := actual_native_same_compact_connection_coefficients_get_one_uniform_price
    O Oo h E H sy po ES Kc cover
  let f := fun n (j : SpinRealSlot) y=>readSpinRealSlot (q n y) j
  have qs (n : ℕ) (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>q n y j) O := by
    have C : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>w n) O := contDiffOn_const
    exact C.smul (actual_native_locally_normalized_spinor_smooth O (z n) (τ n) (Z n) (T n) (tp n) j)
  have fs (n : ℕ) (j : SpinRealSlot) : ContDiffOn ℝ ∞ (f n j) O := by
    rcases j with ⟨i,b⟩
    cases b
    · exact Complex.reCLM.contDiff.comp_contDiffOn (qs n i)
    · exact Complex.imCLM.contDiff.comp_contDiffOn (qs n i)
  have cont (n : ℕ) (j : SpinRealSlot) :
      ContinuousOn (f n j ∘ actualSpaceCubeCL.symm) (actualClosedCube a c e L) :=
    (fs n j).continuousOn.comp actualSpaceCubeCL.symm.continuousOn (fun y hy=>cover (TK y hy))
  have int (g : CubePoint→ℝ) (gs : ContinuousOn g (actualClosedCube a c e L)) :
      Integrable g μ := (gs.integrableOn_compact Dc).mono_set DK
  have U (n : ℕ) (j : SpinRealSlot) : MemLp (f n j ∘ actualSpaceCubeCL.symm) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (((cont n j).mono DK).aestronglyMeasurable Dm)).mpr ?_
    simp only [Real.norm_eq_abs,sq_abs]
    change Integrable ((f n j ∘ actualSpaceCubeCL.symm)^2) μ
    exact int _ ((cont n j).pow 2)
  have qi (n : ℕ) : Integrable (fun y=>sqSpin (q n (actualSpaceCubeCL.symm y))) μ := by
    have C := (actual_native_hRe_components_smooth O (q n) (q n) (qs n) (qs n)).continuousOn
    exact int _ (C.comp actualSpaceCubeCL.symm.continuousOn (fun y hy=>cover (TK y hy)))
  have Ub (n : ℕ) (j : SpinRealSlot) : ‖(U n j).toLp (f n j ∘ actualSpaceCubeCL.symm)‖≤Real.sqrt M := by
    have Q := actual_Lp_norm_sq_integral (U n j)
    have S : (∫ y,(f n j (actualSpaceCubeCL.symm y))^2 ∂μ)≤
        ∫ y,sqSpin (q n (actualSpaceCubeCL.symm y)) ∂μ :=
      integral_mono (int _ ((cont n j).pow 2)) (qi n)
        (fun y=>actual_real_spin_component_square_le_norm _ _)
    change ‖(U n j).toLp (f n j ∘ actualSpaceCubeCL.symm)‖^2=∫ y,‖f n j (actualSpaceCubeCL.symm y)‖^2 ∂μ at Q
    simp only [Real.norm_eq_abs,sq_abs] at Q
    rw [←Real.sqrt_sq (norm_nonneg ((U n j).toLp _))]
    rw [Q]
    exact Real.sqrt_le_sqrt (S.trans (mass n))
  have dSlot (n : ℕ) (j : SpinRealSlot) (i : Ix3) :
      ContinuousOn (fun y=>normCutSpatialPartial (f n j) (actualSpaceCubeCL.symm y) i)
        (actualClosedCube a c e L) := by
    have C : ContinuousOn (fun x=>normCutSpatialPartial (f n j) x i) O :=
      ((((fs n j).fderiv_of_isOpen Oo (by simp : ∞+1≤∞)).clm_apply contDiffOn_const)).continuousOn
    exact C.comp actualSpaceCubeCL.symm.continuousOn (fun y hy=>cover (TK y hy))
  have Pt (n : ℕ) (j : SpinRealSlot) (i : Ix3) (y : CubePoint) (hy : y∈D) :
      (normCutSpatialPartial (f n j) (actualSpaceCubeCL.symm y) i)^2≤
        8*B^2*sqSpin (q n (actualSpaceCubeCL.symm y))+
          6*B^2*(∑ k : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) k)) := by
    let x := actualSpaceCubeCL.symm y
    let u := fun x=>readSpinRealSlot (q₀ n x) j
    have xK : x∈K := TK y (DK hy)
    have xO := cover xK
    have q₀d (i : Fin 2) : DifferentiableAt ℝ (fun y=>q₀ n y i) x := by
      have SX : ContDiffOn ℝ ∞ (fun y=>q₀ n y i) O :=
        actual_native_locally_normalized_spinor_smooth O (z n) (τ n) (Z n) (T n) (tp n) i
      exact ((SX x xO).contDiffAt (Oo.mem_nhds xO)).differentiableAt (by simp)
    have ud : DifferentiableAt ℝ u x := by
      rcases j with ⟨k,b⟩
      cases b
      · exact Complex.reCLM.differentiableAt.comp x (q₀d k)
      · exact Complex.imCLM.differentiableAt.comp x (q₀d k)
    have scale : f n j=(fun y=>w n*u y) := funext
      (fun y=>map_smul (actualReadSpinRealSlotLinear j) (w n) (q₀ n y))
    rw [scale,actual_native_normCutSpatialPartial_const_mul u x i (w n) ud,
      actual_native_real_spin_slot_commutes_with_same_axis_derivative (q₀ n) x i j q₀d,mul_pow]
    have D := actual_native_normalized_same_chart_H1_slot_bound h (z n) (τ n) x (E x) i j B B₀
      (sy x xO) (po x xO) (fun k=>Bf x xK k i) (fun k=>Ba x xK i j k)
    have Db := mul_le_mul_of_nonneg_left D (sq_nonneg (w n))
    have wB : (w n)^2≤1 := by
      calc
        _≤(1:ℝ)^2 := sq_le_sq.mpr (by simpa only [abs_one] using w₀ n)
        _=_ := one_pow _
    have S : 0≤∑ k : Ix3,sqSpin (R n x k) := Finset.sum_nonneg (fun _ _=>actual_sqSpin_nonneg _)
    change _ ≤ 8*B^2*sqSpin (w n • q₀ n x)+6*B^2*(∑ k : Ix3,sqSpin (R n x k))
    rw [actual_true_sqSpin_real_mul]
    exact Db.trans (by
      have p := mul_le_mul_of_nonneg_right wB (mul_nonneg (by positivity : 0≤6*B^2) S)
      linarith only [p])
  have Sg (n : ℕ) (j : SpinRealSlot) (i : Ix3) :
      (∫ y in D,(normCutSpatialPartial (f n j) (actualSpaceCubeCL.symm y) i)^2 ∂cubeLebesgue)≤
        8*B^2*M+6*B^2*G := by
    let g := fun y=>∑ k : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) k)
    have Rm : Integrable g μ := energyI n
    have U := integral_mono_ae (int _ ((dSlot n j i).pow 2))
      (((qi n).const_mul (8*B^2)).add (Rm.const_mul (6*B^2)))
      ((ae_restrict_mem Dm).mono fun y h=>Pt n j i y h)
    change (∫ y,(normCutSpatialPartial (f n j) (actualSpaceCubeCL.symm y) i)^2 ∂μ)≤
      (∫ y,8*B^2*sqSpin (q n (actualSpaceCubeCL.symm y))+6*B^2*g y ∂μ) at U
    rw [integral_add ((qi n).const_mul (8*B^2)) (Rm.const_mul (6*B^2)),integral_const_mul,integral_const_mul] at U
    exact U.trans (add_le_add (mul_le_mul_of_nonneg_left (mass n) (by positivity))
      (mul_le_mul_of_nonneg_left (energy n) (by positivity)))
  have pack (j : SpinRealSlot) := actual_native_chart_sequence_registers_full_cube_Rellich
    a c e L Lp O Oo cover (fun n=>f n j) (fun n=>fs n j) (fun n=>U n j)
    (Real.sqrt M) (3*(8*B^2*M+6*B^2*G)) (by positivity) (fun n=>Ub n j)
    (fun n=>by linarith only [Sg n j 0,Sg n j 1,Sg n j 2])
  choose P hP using pack
  exact ⟨U,P,fun n j=>hP j n⟩

#print axioms actual_native_locally_normalized_spinor_smooth
#print axioms actual_normalized_chart_full_cube_prices_produce_four_real_Rellich_packets
end
end EMClassification.Tod3.SpinClifford
