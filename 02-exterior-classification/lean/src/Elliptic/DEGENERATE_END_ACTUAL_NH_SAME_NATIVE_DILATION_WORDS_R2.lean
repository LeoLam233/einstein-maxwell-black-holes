import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_R3
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2
import TOD2_CORNER_GNC_ACTUAL_FLAT_PERIODIC_MINUS_SAME_TIME_ZERO_R3

/-! All actual derivatives of the radial-flat remainder remain
small after the singular *physical* Gaussian dilation. Each
time differentiation may cost one inverse factor, and the
arbitrary vanishing order of the same remainder pays it. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHDilationWordWeight (ε : ℝ) (I : List Ix4) : ℝ :=
  (I.map (actualNHDilationWeights ε)).prod

theorem actualNH_same_native_dilation_derivative_on_axes (ε : ℝ) (x : SpaceTimeModel) (i : Ix4) :
    gncActualFourQuadrantBoostCL ε⁻¹ (eAxis i)=actualNHDilationWeights ε i • eAxis i := by
  have eq := (gnc_actual_four_quadrant_boost_has_true_fderiv ε⁻¹ x).fderiv
  obtain ⟨A,B,C,D⟩ := gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues ε⁻¹ x
  rw [eq] at A B C D
  fin_cases i
  · exact A
  · change gncActualFourQuadrantBoostCL ε⁻¹ (eAxis 1)=ε • eAxis 1
    simpa only [inv_inv] using B
  · change gncActualFourQuadrantBoostCL ε⁻¹ (eAxis 2)=(1:ℝ) • eAxis 2
    rw [one_smul]; exact C
  · change gncActualFourQuadrantBoostCL ε⁻¹ (eAxis 3)=(1:ℝ) • eAxis 3
    rw [one_smul]; exact D

theorem actualNH_same_native_dilation_scales_all_physical_words
    (ε : ℝ) (f : SpaceTimeModel→ℝ) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V) (D : MapsTo (actualNHDilation ε) V U)
    (F : ContDiffOn ℝ ∞ f U) (I : List Ix4) :
    EqOn (gncActualOrdinaryWord I (f∘actualNHDilation ε))
      (fun x=>actualNHDilationWordWeight ε I*gncActualOrdinaryWord I f (actualNHDilation ε x)) V := by
  have S (J : List Ix4) : ContDiffOn ℝ ∞ (gncActualOrdinaryWord J f) U := by
    induction J with
    | nil => exact F
    | cons i J ih => exact gnc_actual_smooth_partial_on_open _ _ Uo ih i
  induction I with
  | nil =>
    intro x _
    simp [actualNHDilationWordWeight,gncActualOrdinaryWord]
  | cons i I ih =>
    intro x X
    let u := gncActualOrdinaryWord I f
    let d := actualNHDilation ε
    let m := actualNHDilationWordWeight ε I
    have A : HasFDerivAt d (gncActualFourQuadrantBoostCL ε⁻¹) x :=
      gnc_actual_four_quadrant_boost_has_true_fderiv ε⁻¹ x
    have du := ((S I).contDiffAt (Uo.mem_nhds (D X))).differentiableAt (by simp)
    have r := (du.hasFDerivAt.comp x A).const_mul m
    have e : gncActualOrdinaryWord I (f∘d)=ᶠ[𝓝 x](fun y=>m*u (d y)) :=
      (Vo.eventually_mem X).mono (fun y Y=>ih Y)
    change fderiv ℝ (gncActualOrdinaryWord I (f∘d)) x (eAxis i)=
      (actualNHDilationWeights ε i*m)*fderiv ℝ u (d x) (eAxis i)
    rw [e.fderiv_eq,show fderiv ℝ (fun y=>m*u (d y)) x=_ from r.fderiv,
      _root_.smul_apply,ContinuousLinearMap.comp_apply,actualNH_same_native_dilation_derivative_on_axes ε x i,
      map_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem actualNH_same_native_dilation_word_weight_le (ε : ℝ)
    (E₀ : 0<ε) (E₁ : ε≤1) (I : List Ix4) :
    |actualNHDilationWordWeight ε I|≤(ε⁻¹)^I.length := by
  have ip : 0<ε⁻¹ := inv_pos.mpr E₀
  have io : 1≤ε⁻¹ := by
    have p := div_le_div_of_nonneg_right E₁ E₀.le
    rwa [div_self E₀.ne',one_div] at p
  have w (i : Ix4) : |actualNHDilationWeights ε i|≤ε⁻¹ := by
    fin_cases i
    · exact (abs_of_pos ip).le
    · exact (abs_of_pos E₀).trans_le (E₁.trans io)
    · exact abs_one.trans_le io
    · exact abs_one.trans_le io
  induction I with
  | nil => simp [actualNHDilationWordWeight]
  | cons i I ih =>
    change |actualNHDilationWeights ε i*actualNHDilationWordWeight ε I|≤(ε⁻¹)^(I.length+1)
    rw [abs_mul,pow_succ,mul_comm ((ε⁻¹)^I.length)]
    exact mul_le_mul (w i) ih (abs_nonneg _) ip.le

theorem actualNH_same_flat_word_after_dilation_costs_only_one_power
    (ε r C : ℝ) (E₀ : 0<ε) (E₁ : ε≤1) (C₀ : 0≤C) (I : List Ix4)
    (x : SpaceTimeModel) (xr : |axisRead 1 x|≤r)
    (f : SpaceTimeModel→ℝ) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V) (D : MapsTo (actualNHDilation ε) V U)
    (F : ContDiffOn ℝ ∞ f U) (X : x∈V)
    (flat : |gncActualOrdinaryWord I f (actualNHDilation ε x)|≤
      C*|axisRead 1 (actualNHDilation ε x)|^(I.length+1)) :
    |gncActualOrdinaryWord I (f∘actualNHDilation ε) x|≤C*r^(I.length+1)*ε := by
  have r0 : 0≤r := (abs_nonneg _).trans xr
  have R := (actualNH_same_native_dilation_axis_reads ε x).2.1
  rw [R,abs_mul,abs_of_pos E₀,mul_pow] at flat
  have A := actualNH_same_native_dilation_scales_all_physical_words ε f U V Uo Vo D F I X
  change gncActualOrdinaryWord I (f∘actualNHDilation ε) x=_ at A
  rw [A,abs_mul]
  calc
    _ ≤ (ε⁻¹)^I.length*(C*(ε^(I.length+1)*|axisRead 1 x|^(I.length+1))) :=
      mul_le_mul (actualNH_same_native_dilation_word_weight_le ε E₀ E₁ I) flat (abs_nonneg _)
        (pow_nonneg (inv_nonneg.mpr E₀.le) _)
    _ ≤ (ε⁻¹)^I.length*(C*(ε^(I.length+1)*r^(I.length+1))) := by gcongr
    _ = _ := by
      have Q : (ε⁻¹)^I.length*ε^I.length=1 := by rw [←mul_pow,inv_mul_cancel₀ E₀.ne',one_pow]
      rw [pow_succ]
      calc
        _ = ((ε⁻¹)^I.length*ε^I.length)*(C*r^(I.length+1)*ε) := by ring
        _ = _ := by rw [Q,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_native_dilation_derivative_on_axes
#print axioms EMClassification.Tod4.actualNH_same_native_dilation_scales_all_physical_words
#print axioms EMClassification.Tod4.actualNH_same_flat_word_after_dilation_costs_only_one_power
