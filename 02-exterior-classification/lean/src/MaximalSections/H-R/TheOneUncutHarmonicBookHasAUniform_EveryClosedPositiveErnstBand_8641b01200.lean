import C30RSeatEndsTheOneUncutHarmonicReceiptPaysEveryPhysicalRegularSharpCoefficientAndItsFasterMixedRowThroughoutEachPositiveCanonicalParameterIntervalR2
import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U:Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H:ClassificationInput (M:=M) (S:=U)} {τ:ℝ}

set_option maxHeartbeats 0 in
/-- A simultaneous zeroth-order price for the physical canonical
matrix on the original uncut harmonic chart. Each spatial and
time slot uses its own already proved estimate, and the actual
off-diagonal row keeps its faster decay. The parameter band is
fixed strictly above zero before the physical radius is chosen. -/
theorem c30rTod5_the_same_uncut_harmonic_field_pays_one_normalized_four_matrix_tolerance_throughout_any_closed_positive_parameter_band
    (D:RestActualOriginalPhysicalEndReceipt H τ) (δ:ℝ) (dp:0<δ)
    (ε:ℝ) (ep:0<ε) :
    let f:=physicalHarmonicEndFieldBook H τ D
    let g:=fun x:SpaceModel=>originalPhysicalAFBookMetric (f x)
    let I₀:=c30rTod5ActualTimeSpatialBlock (-1) (1:Matrix Ix3 Ix3 ℝ)
    ∃ R≥max D.productRadius D.cutRadius,∀ x:SpaceModel,R<‖x‖→∀ s∈Icc δ 1,
      (s,f x)∈originalHarmonicSharpRoom ∧
      ((g x).transpose=g x →
      dist (c30rAFNormalizedSharpMatrix s (g x) (originalPhysicalAFBookU (f x))) I₀<ε) := by
  classical
  intro f g I₀
  obtain ⟨reg,mix⟩:=
    the_same_actual_harmonic_field_has_uniform_sharp_regular_and_mixed_derivative_prices_to_every_order_without_assuming_a_tail_for_the_transformed_fields H τ D δ dp
  let T:=Option (Ix3×Ix3)
  have one (i:T) := reg i 0
  choose Rt Rlo At Ap test using one
  have two (i:Ix3) := mix i 0
  choose Rm Rml Am Amp mixed using two
  let A₀:ℝ := (∑i:T, At i)+(∑i:Ix3,Am i)
  let R₀:ℝ := (∑i:T,Rt i)+(∑i:Ix3,Rm i)
  have rt (i:T):0≤Rt i := zero_le_one.trans ((le_max_right _ _).trans (Rlo i))
  have rm (i:Ix3):0≤Rm i := zero_le_one.trans ((le_max_right _ _).trans (Rml i))
  have atA (i:T):At i≤A₀ :=
    (Finset.single_le_sum (fun j _=>Ap j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>Amp j))
  have amA (i:Ix3):Am i≤A₀ :=
    (Finset.single_le_sum (fun j _=>Amp j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _=>Ap j))
  have rtR (i:T):Rt i≤R₀ :=
    (Finset.single_le_sum (fun j _=>rt j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>rm j))
  have rmR (i:Ix3):Rm i≤R₀ :=
    (Finset.single_le_sum (fun j _=>rm j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _=>rt j))
  have An:0≤A₀ := add_nonneg (Finset.sum_nonneg fun j _=>Ap j) (Finset.sum_nonneg fun j _=>Amp j)
  have rd:max D.productRadius D.cutRadius≤R₀:=
    ((le_max_left _ _).trans (Rlo none)).trans (rtR none)
  let R:=R₀+1+A₀/ε
  have r1:1≤R₀:=(le_max_right _ _).trans ((Rlo none).trans (rtR none))
  have rr:R₀≤R:=by dsimp only [R]; linarith only [div_nonneg An ep.le]
  refine ⟨R,rd.trans rr,?_⟩
  intro x hx s hs
  have xr := rr.trans_lt hx
  have xp:0<‖x‖ := zero_lt_one.trans_le (r1.trans xr.le)
  have res:(s,f x)∈originalHarmonicSharpRoom:=
    ((test none s hs).2 x ((rtR none).trans_lt xr)).1
  refine ⟨res,?_⟩
  intro whole
  obtain ⟨_,_,_,_,flat,slots⟩ :=
    the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization
  let M₀:=c30rAFNormalizedSharpMatrix s (g x) (originalPhysicalAFBookU (f x))
  have sym:M₀.transpose=M₀ := c30r_real_normalized_sharp_matrix_is_symmetric s _ _ whole
  have mf:=slots (s,f x) res
  have C (i:T) : |originalHarmonicRegularAFEntry i (s,f x)-originalHarmonicRegularAFEntry i (s,0)|≤A₀/‖x‖ :=
    (show |originalHarmonicRegularAFEntry i (s,f x)-originalHarmonicRegularAFEntry i (s,0)|≤At i/‖x‖ by
      simpa only [Real.norm_eq_abs] using ((test i s hs).2 x ((rtR i).trans_lt xr)).2.1).trans
       (div_le_div_of_nonneg_right (atA i) xp.le)
  have mix₀ (i:Ix3):|M₀ i.succ 0|≤A₀/‖x‖:=by
    have b:= (mixed i s hs).2 x ((rmR i).trans_lt xr)
    have u : |M₀ i.succ 0|≤Am i*actualOuterLogWeight x/‖x‖^2:=by
      have eq : M₀ i.succ 0=originalHarmonicFastMixedAFFactor (s,f x)*g x i.succ 0:=mf.2.2 i
      rw [eq]
      simpa [Real.norm_eq_abs] using b
    have log : actualOuterLogWeight x≤‖x‖:=by
      change 1+Real.log ‖x‖≤‖x‖
      linarith only [Real.log_le_sub_one_of_pos xp]
    calc
      _≤Am i*actualOuterLogWeight x/‖x‖^2:=u
      _≤Am i*‖x‖/‖x‖^2:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log (Amp i)) (sq_nonneg _)
      _=Am i/‖x‖:=by field_simp [xp.ne']
      _≤A₀/‖x‖:=div_le_div_of_nonneg_right (amA i) xp.le
  have all (i j:Ix4):|M₀ i j-I₀ i j|≤A₀/‖x‖:=by
    cases i using Fin.cases <;> cases j using Fin.cases
    · have eq:M₀ 0 0 = originalHarmonicRegularAFEntry none (s,f x):=mf.1
      have F:I₀ 0 0=originalHarmonicRegularAFEntry none (s,0):=(flat s (dp.trans_le hs.1)).1.symm
      rw [eq,F];exact C none
    · rename_i j
      have T : M₀ 0 j.succ=M₀ j.succ 0 :=
        (congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a j.succ 0) sym)
      rw [T]
      simpa only [I₀,c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,Fin.cases_succ,sub_zero] using mix₀ j
    · rename_i i
      simpa only [I₀,c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,Fin.cases_succ,sub_zero] using mix₀ i
    · rename_i i j
      have eq:M₀ i.succ j.succ = originalHarmonicRegularAFEntry (some (i,j)) (s,f x):=mf.2.1 i j
      have F:I₀ i.succ j.succ=originalHarmonicRegularAFEntry (some (i,j)) (s,0):=by
        rw [(flat s (dp.trans_le hs.1)).2]
        simp [I₀,c30rTod5ActualTimeSpatialBlock,Matrix.one_apply]
      rw [eq,F];exact C (some (i,j))
  have price : A₀/‖x‖<ε := by
    apply (div_lt_iff₀ xp).mpr
    have H₀ : A₀/ε<‖x‖:=lt_of_le_of_lt (by dsimp only [R]; linarith only [r1]) hx
    have Z := (div_lt_iff₀ ep).mp H₀
    rwa [mul_comm] at Z
  rw [dist_eq_norm]
  exact (((Matrix.norm_le_iff (div_nonneg An xp.le)).mpr
    (fun i j=>by simpa only [Matrix.sub_apply,Real.norm_eq_abs] using all i j))).trans_lt price

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_uncut_harmonic_field_pays_one_normalized_four_matrix_tolerance_throughout_any_closed_positive_parameter_band
