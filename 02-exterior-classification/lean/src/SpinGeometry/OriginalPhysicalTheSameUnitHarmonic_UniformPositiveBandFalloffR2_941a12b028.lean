import C30RTod5TheAlreadyChosenUnitHarmonicChartReadsItsOwnCanonicalErnstPotentialAndPhysicalFourMetricR2
import C30RSeatEndsTheOriginalUncutHarmonicFieldsGenerateTheSmoothPhysicalSharpSlotsAndTheirExactFlatValuesOnOneCommonPositiveChamberOfTheErnstParameterR3

/-! The same literal harmonic book yields the physical comparison L at the
actual selected chart. Its leading value on a fixed positive band is
s(1+s)/2. The comparison proof uses no independently chosen L at infinity. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

def c30rTod2ActualHarmonicBookComparisonL (t : ℝ×AFOriginalFields) : ℝ :=
  c30rAFSharpD (originalHarmonicSharpState t)/(c30rAFSharpQ (originalHarmonicSharpState t)/(1+t.1))

private theorem same_harmonic_state_is_smooth :
    ContDiff ℝ ∞ originalHarmonicSharpState := by
  have coords (i j : Ix4) : ContDiff ℝ ∞ (fun h : AFOriginalFields=>originalPhysicalAFBookMetric h i j) :=
    contDiff_const.add (show AFOriginalFields→L[ℝ]ℝ from ContinuousLinearMap.proj (some (Sum.inl (i,j)))).contDiff
  let R : AFOriginalFields→ℝ :=
    fun h=> -originalPhysicalAFBookMetric h 0 0-(h (some (Sum.inr false)))^2-(h (some (Sum.inr true)))^2
  have val (i : AFPhysicalHarmonicSlots) : ContDiff ℝ ∞ (fun h : AFOriginalFields=>h i) :=
    (show AFOriginalFields→L[ℝ]ℝ from ContinuousLinearMap.proj i).contDiff
  have rc : ContDiff ℝ ∞ R := ((coords 0 0).neg.sub ((val _).pow 2)).sub ((val _).pow 2)
  have U : ContDiff ℝ ∞ originalPhysicalAFBookU := by
    have e : originalPhysicalAFBookU=(fun h : AFOriginalFields=>(1-((R h:ℂ)+Complex.I*(h none:ℂ)))/2) := by
      funext h
      have read : (⟨R h,h none⟩:ℂ)=(R h:ℂ)+Complex.I*(h none:ℂ) := by apply Complex.ext <;> simp
      change (1-(⟨R h,h none⟩:ℂ))/2=_
      rw [read]
    rw [e]
    exact (contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp rc).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (val none))))).div_const 2
  exact contDiff_fst.prodMk ((((coords 0 0).comp contDiff_snd).add contDiff_const).prodMk (U.comp contDiff_snd))

private theorem same_harmonic_L_is_smooth_on_its_true_chamber :
    ContDiffOn ℝ ∞ c30rTod2ActualHarmonicBookComparisonL originalHarmonicSharpRoom := by
  have zC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2) := contDiff_snd.comp contDiff_snd
  have reC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2.re) := Complex.reCLM.contDiff.comp zC
  have imC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2.im) := Complex.imCLM.contDiff.comp zC
  have sc : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.1) := contDiff_fst
  have k := (contDiff_const (c:=(1:ℝ))).sub sc
  have d : ContDiff ℝ ∞ c30rAFSharpD :=
    ((sc.add (k.mul reC)).pow 2).add ((k.mul imC).pow 2)
  have q : ContDiff ℝ ∞ c30rAFSharpQ := by unfold c30rAFSharpQ; fun_prop
  unfold c30rTod2ActualHarmonicBookComparisonL
  have den : ContDiffOn ℝ ∞ (fun t : ℝ×AFOriginalFields=>
      c30rAFSharpQ (originalHarmonicSharpState t)/(1+t.1)) originalHarmonicSharpRoom :=
    ((q.comp same_harmonic_state_is_smooth).contDiffOn).div
      ((contDiff_const.add contDiff_fst).contDiffOn)
      (fun t T=>ne_of_gt (show 0<1+t.1 by linarith only [T.1]))
  exact (d.comp same_harmonic_state_is_smooth).contDiffOn.div den
    (fun t T=>(div_pos T.2.1 (show 0<1+t.1 by linarith only [T.1])).ne')

private theorem same_harmonic_L_has_flat_value (s : ℝ) (sp : 0<s) :
    c30rTod2ActualHarmonicBookComparisonL (s,0)=s*(1+s)/2 := by
  have u : originalPhysicalAFBookU (0:AFOriginalFields)=0 := by
    apply Complex.ext <;>
      norm_num [originalPhysicalAFBookU,originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply]
  have f : originalHarmonicSharpState (s,0)=(s,(0:(ℝ × ℂ))) := by
    simp [originalHarmonicSharpState,u,originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply]
  unfold c30rTod2ActualHarmonicBookComparisonL
  rw [f]
  have hd : c30rAFSharpD (s,(0:(ℝ × ℂ)))=s^2 := by simp [c30rAFSharpD]
  have hq : c30rAFSharpQ (s,(0:(ℝ × ℂ)))=2*s := by simp [c30rAFSharpQ]
  rw [hd,hq]
  change s^2/(2*s/(1+s))=s*(1+s)/2
  field_simp [sp.ne',show 1+s≠0 by positivity] <;> ring

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel V]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ V]
  {H : ClassificationInput (M:=M) (S:=V)} {τ : ℝ}

private theorem same_canonical_L_is_the_literal_harmonic_book_value
    (Qe : ActualNormalizedErnstPotentials H) (s : ℝ) (sp : 0<s)
    (p : M) (u : AFOriginalFields)
    (m : originalPhysicalAFBookMetric u 0 0=H.g p (H.T p) (H.T p))
    (v : originalPhysicalAFBookU u=(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2) :
    c30rTod2ActualHarmonicBookComparisonL (s,u)=c30rGlobalL Qe s p := by
  let U : ℂ := (1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2
  have d : c30rAFSharpD (originalHarmonicSharpState (s,u))=actualPhysicalD H Qe.a Qe.b Qe.ψ s p := by
    have dd : ‖(s:ℂ)+(1-(s:ℂ))*U‖^2=actualPhysicalD H Qe.a Qe.b Qe.ψ s p := by
      rw [Complex.sq_norm]
      change Complex.normSq _=Complex.normSq (denominator U (s:ℂ))
      congr 1
      unfold denominator
      ring
    rw [←dd,Complex.sq_norm]
    unfold c30rAFSharpD originalHarmonicSharpState
    change (s+(1-s)*(originalPhysicalAFBookU u).re)^2+((1-s)*(originalPhysicalAFBookU u).im)^2=_
    rw [v]
    change (s+(1-s)*U.re)^2+((1-s)*U.im)^2=_
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im]
    ring
  have q : c30rAFSharpQ (originalHarmonicSharpState (s,u))/(1+s)=
      sharpQ (c30rSourceLambda s) (c30rOriginalF H p) := by
    change (2*s+(1-s)*(originalPhysicalAFBookMetric u 0 0+1))/(1+s)=_
    rw [m]
    unfold c30rSourceLambda c30rOriginalF sharpQ
    field_simp [show 1+s≠0 by positivity] <;> ring
  unfold c30rTod2ActualHarmonicBookComparisonL c30rGlobalL
  change c30rAFSharpD (originalHarmonicSharpState (s,u))/
      (c30rAFSharpQ (originalHarmonicSharpState (s,u))/(1+s))=_
  rw [d,q]

/-- The L actually used at each true harmonic label, for the same choice of
N, Ernst potentials and original zero time, has one uniform inverse radius
gain on the full fixed positive parameter band. -/
theorem c30rTod2_the_same_original_unit_harmonic_ADM_chart_pays_the_true_physical_comparison_L_at_every_original_zero_event
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit : N.a=1) (qa : N.electric=Qe.a) (qb : N.magnetic=Qe.b) (qψ : N.twist=Qe.ψ)
    (k : OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e : OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere)) (b : ℝ)
    (AF : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (δ : ℝ) (δp : 0<δ) :
    ∃ R≥max N.productRadius N.cutRadius, ∃ A≥0,
      ∀ x : SpaceModel,R<‖x‖→∀ s∈Icc δ (1:ℝ),
        |c30rGlobalL Qe s (N.product (0,k.symm x)).val-s*(1+s)/2|≤A/‖x‖ := by
  let f := physicalHarmonicEndFieldBook H τ N
  let S := max N.productRadius N.cutRadius
  obtain ⟨c,words,_,_,_⟩ :=
    the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ N
  obtain ⟨oo,base,_,_,_,_⟩ :=
    the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization
  have bas (s : ℝ) (ss : s∈Icc δ 1) : (s,(0:AFOriginalFields))∈originalHarmonicSharpRoom :=
    base s (δp.trans_le ss.1)
  obtain ⟨R,R₁,A,A₀,pay⟩ :=
    one_original_finite_harmonic_state_gives_the_zeroth_and_all_differentiated_inverse_radius_gains_of_every_smooth_Ernst_coefficient_uniformly_in_its_true_parameter
      f S c words δ _ oo bas _ same_harmonic_L_is_smooth_on_its_true_chamber 0
  letI := H.actualOrbitChartedSpace
  obtain ⟨R₀,R₀r,read⟩ :=
    c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric
      N Qe unit qa qb qψ k e b AF
  refine ⟨max R R₀,R₀r.trans (le_max_right _ _),A,A₀,?_⟩
  intro x X s sJ
  obtain ⟨ax,met,v⟩ := read x ((le_max_right _ _).trans_lt X)
  let z := restTimeWrittenSlice 0 x
  let Y := fun w : SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 w).val
  let p := Y z
  let D := mfderiv STModel STModel Y z
  have m : originalPhysicalAFBookMetric (f x) 0 0=H.g p (H.T p) (H.T p) := by
    rw [←show H.g p (D (eAxis 0)) (D (eAxis 0))=originalPhysicalAFBookMetric (f x) 0 0 from met 0 0]
    rw [show D (eAxis 0)=H.T p from ax]
  have u : originalPhysicalAFBookU (f x)=(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2 := v.symm
  have evt : p=(N.product (0,k.symm x)).val := by
    change (N.product ((1:ℝ)*z 0,k.symm (restActualGraphProjection z))).val=_
    rw [show z=restTimeWrittenSlice 0 x from rfl,rest_actual_graph_projection_slice,
      (rest_time_written_slice_reads 0 x 0).1,mul_zero]
  have same := same_canonical_L_is_the_literal_harmonic_book_value Qe s (δp.trans_le sJ.1) p (f x) m u
  rw [←evt,←same,←same_harmonic_L_has_flat_value s (δp.trans_le sJ.1)]
  have bound := ((pay s sJ).2 x ((le_max_left _ _).trans_lt X)).2.2.1
  simpa only [Real.norm_eq_abs] using bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_original_unit_harmonic_ADM_chart_pays_the_true_physical_comparison_L_at_every_original_zero_event

