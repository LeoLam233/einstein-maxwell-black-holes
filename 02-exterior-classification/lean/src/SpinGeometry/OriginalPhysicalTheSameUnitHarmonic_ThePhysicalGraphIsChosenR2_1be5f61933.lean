import C30RTod5TheSameActualUnitHarmonicFarPagePaysTheTruePositiveParameterNonlinearOuterCutoffBeforeChoosingAnyAngleR2

/-! Expose the complete uniform true Cartesian matrix closeness already
used privately in the outer cutoff proof. The target is the real physical
canonical metric, in the very same unit harmonic chart, rather than a
rounded polar cap or the separately normalized coefficient array. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "M₄" => (Matrix Ix4 Ix4 ℝ)
local notation "I₀" => (c30rTod5ActualTimeSpatialBlock (-1) (1 : Matrix Ix3 Ix3 ℝ))

variable {M V:Type*} [TopologicalSpace M] [TopologicalSpace V]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel V]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ V]
variable {H:ClassificationInput (M:=M) (S:=V)} {τ:ℝ}
local notation "Q" => C30RBase H
local notation "E" => SpaceTimeModel


set_option maxHeartbeats 900000 in
theorem c30rTod2_the_same_unit_ADM_harmonic_writer_has_its_true_four_matrix_uniformly_close_to_the_original_positive_band_model
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit : N.a=1) (qa : N.electric=Qe.a) (qb : N.magnetic=Qe.b) (qψ : N.twist=Qe.ψ)
    (k : OpenPartialHomeomorph Q SpaceModel) (eAF : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)) (B : ℝ)
    (AF : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ η : ℝ) (dp : 0<δ) (ep : 0<η) :
    ∃ R≥max N.productRadius N.cutRadius,∀ x : SpaceModel,R<‖x‖→
      ∀ s∈Icc δ 1,
      let X := fun w : E=>(restMassActualProductChartRead N.product k 1 w).val
      let G := restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 x)
      dist G (c30rTod5CanonicalUnitOuterCartesianModel s)<η := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  obtain ⟨R₀,R₀r,read⟩:=c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric N Qe unit qa qb qψ k eAF B AF
  obtain ⟨R₁,R₁r,close⟩:=c30rTod5_the_same_uncut_harmonic_field_pays_one_normalized_four_matrix_tolerance_throughout_any_closed_positive_parameter_band N δ dp
    (δ^2*η) (mul_pos (sq_pos_of_pos dp) ep)
  refine ⟨max R₀ R₁,R₀r.trans (le_max_left _ _),?_⟩
  intro x xr s hs X G
  let z:=restTimeWrittenSlice 0 x
  let p:=X z
  let J:=mfderiv STModel STModel X z
  let f:=physicalHarmonicEndFieldBook H τ N x
  obtain ⟨axis,met,potential⟩:=read x ((le_max_left _ _).trans_lt xr)
  let g:=originalPhysicalAFBookMetric f
  let U:=originalPhysicalAFBookU f
  let v : M₄ := c30rAFNormalizedSharpMatrix s g U
  have sy:g.transpose=g:=by
    ext i j
    change g j i=g i j
    calc
      g j i = H.g p (J (eAxis j)) (J (eAxis i)) := (met j i).symm
      _ = H.g p (J (eAxis i)) (J (eAxis j)) := actualMetric_symmetry H.g H.lorentz p _ _
      _ = g i j := met i j
  have sp:=dp.trans_le hs.1
  obtain ⟨room,normBound⟩:=close x ((le_max_right _ _).trans_lt xr) s hs
  have near : dist v I₀<δ^2*η:=normBound sy
  let g₀ : M₄ :=fun i j=>H.g p (J (eAxis i)) (J (eAxis j))
  have ge:g₀=g:=by ext i j;exact met i j
  have Dp : 0<c30rAFSharpD (s,(g₀ 0 0+1,(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2)) := by
    rw [ge,potential]
    exact room.2.2
  have Qp : 0<c30rAFSharpQ (s,(g₀ 0 0+1,(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2)) := by
    rw [ge,potential]
    exact room.2.1
  let c (i:Ix4) := c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
  have cv (i j:Ix4): v i j=c i*c j*G i j := by
    have source := the_same_normalized_original_rest_time_axis_reads_the_actual_global_Ernst_tensor_in_its_exact_constant_AF_units
      H Qe p J axis s sp hs.2 Dp Qp i j
    change c30rAFNormalizedSharpMatrix s g₀ ((1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2) i j=
      c30rGlobalSharpTensor Qe s p (c i • J (eAxis i)) (c j • J (eAxis j)) at source
    rw [ge,potential] at source
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at source
    calc
      v i j = c j*(c i*G i j) := source
      _ = c i*c j*G i j := by ring
  have cz (i:Ix4):δ≤c i:=by
    have l1:= (c30r_real_sharp_length_unit_is_actual_normalizer s sp hs.2).1
    cases i using Fin.cases
    · have l : s≤2*s/(1+s):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr hs.2)])
      change δ≤c30rAFSharpLengthUnit s*(2*s/(1+s))
      exact hs.1.trans (l.trans (le_mul_of_one_le_left (sp.le.trans l) l1))
    · simpa only [c,c30rAFSharpUnit,Fin.succ_ne_zero,if_false,mul_one] using
        ((hs.1.trans hs.2).trans l1)
  have flat := c30rTod5_the_literal_outer_cap_in_its_actual_parameter_units_is_the_same_normalized_flat_model s sp hs.2
  have err (i j:Ix4) : |G i j-c30rTod5CanonicalUnitOuterCartesianModel s i j| <η:=by
    have bound : |v i j-I₀ i j|<δ^2*η:=by
      have H₀ := (Matrix.norm_le_iff (norm_nonneg (v-I₀))).mp (le_rfl : ‖v-I₀‖≤‖v-I₀‖) i j
      rw [dist_eq_norm] at near
      exact (show |v i j-I₀ i j|≤‖v-I₀‖ by simpa only [Matrix.sub_apply,Real.norm_eq_abs] using H₀).trans_lt near
    have p0:0<c i*c j:=mul_pos (dp.trans_le (cz i)) (dp.trans_le (cz j))
    rw [cv i j,←flat i j,←mul_sub,abs_mul,abs_of_pos p0] at bound
    have c0:δ^2≤c i*c j:=by rw [pow_two];exact mul_le_mul (cz i) (cz j) dp.le (dp.trans_le (cz i)).le
    exact (lt_of_mul_lt_mul_left (bound.trans_le (mul_le_mul_of_nonneg_right c0 ep.le)) p0.le)
  have ff:dist G (c30rTod5CanonicalUnitOuterCartesianModel s)<η:=by
    rw [dist_eq_norm,Matrix.norm_lt_iff ep]
    intro i j
    simpa only [Matrix.sub_apply,Real.norm_eq_abs] using err i j
  exact ff

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_unit_ADM_harmonic_writer_has_its_true_four_matrix_uniformly_close_to_the_original_positive_band_model
