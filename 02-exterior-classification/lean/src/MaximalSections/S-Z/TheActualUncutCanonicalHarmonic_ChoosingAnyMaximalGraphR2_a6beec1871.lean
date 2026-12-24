import C30RTod5TheAlreadyChosenUnitHarmonicChartReadsItsOwnCanonicalErnstPotentialAndPhysicalFourMetricR2
import C30RTod5TheOneUncutHarmonicBookHasAUniformGenuineNormalizedFourMatrixOnEveryClosedPositiveErnstBand
import C30RTod5TheSameActualUnitHarmonicFarPagePaysTheTruePositiveParameterNonlinearOuterCutoffBeforeChoosingAnyAngleR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix C30RSeatEnds
open Tod3.Recovery Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M V:Type*}[TopologicalSpace M][TopologicalSpace V]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel V][IsManifold STModel ∞ M][IsManifold CutModel ∞ V]
  {H:ClassificationInput (M:=M) (S:=V)} {τ:ℝ}

set_option maxHeartbeats 0 in
/-- The ambient derivatives are those of the original canonical
deformation in the unchanged physical harmonic chart. The common
positive parameter band is fixed before the far radius, and the
unscaled metric and the normalized field book are not identified. -/
theorem c30rTod5_the_same_original_sharp_cartesian_four_matrix_is_smooth_and_keeps_its_measured_uniform_spatial_derivative_rate_at_every_positive_order
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(i j:Ix4)(n:ℕ)(np:0<n):
    let X:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=fun (s:ℝ)(y:SpaceModel)=>restMassActualNativeSpacetimeTensorPull X
      (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    ∃ R≥1,∃ A≥0,∀s∈Icc δ 1,
      let g:=fun y=>G s y i j
      ContDiffOn ℝ ∞ g (restActualExteriorOpen R) ∧
      ∀y:SpaceModel,R<‖y‖→‖iteratedFDeriv ℝ n g y‖≤A/‖y‖^(n+1):=by
  intro X G
  letI:=H.actualOrbitChartedSpace
  let f:=physicalHarmonicEndFieldBook H τ N
  obtain ⟨Ra,_,read⟩:=c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric N Qe unit qa qb qψ k eAF B AF
  obtain ⟨Rb,_,room⟩:=c30rTod5_the_same_uncut_harmonic_field_pays_one_normalized_four_matrix_tolerance_throughout_any_closed_positive_parameter_band N δ dp 1 zero_lt_one
  obtain ⟨reg,mix⟩:=the_same_actual_harmonic_field_has_uniform_sharp_regular_and_mixed_derivative_prices_to_every_order_without_assuming_a_tail_for_the_transformed_fields H τ N δ dp
  let v:=fun (s:ℝ)(y:SpaceModel)=>c30rAFNormalizedSharpMatrix s (originalPhysicalAFBookMetric (f y)) (originalPhysicalAFBookU (f y))
  let c:=fun (s:ℝ)(i:Ix4)=>c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
  have cv(s:ℝ)(hs:s∈Icc δ 1)(y:SpaceModel)(ya:Ra<‖y‖)(yb:Rb<‖y‖)(i j:Ix4):
      v s y i j=c s i*c s j*G s y i j:=by
    let z:=restTimeWrittenSlice 0 y
    let p:=X z
    let D:=mfderiv STModel STModel X z
    let g₀:=fun i j:Ix4=>H.g p (D (eAxis i)) (D (eAxis j))
    obtain ⟨axis,met,potential⟩:=read y ya
    have gg:g₀=originalPhysicalAFBookMetric (f y):=by ext a b;exact met a b
    have rp:=(room y yb s hs).1
    have dP:0<c30rAFSharpD (s,(g₀ 0 0+1,(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2)):=by rw [gg,potential];exact rp.2.2
    have qP:0<c30rAFSharpQ (s,(g₀ 0 0+1,(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2)):=by rw [gg,potential];exact rp.2.1
    have source:=the_same_normalized_original_rest_time_axis_reads_the_actual_global_Ernst_tensor_in_its_exact_constant_AF_units
      H Qe p D axis s (dp.trans_le hs.1) hs.2 dP qP i j
    change c30rAFNormalizedSharpMatrix s g₀ ((1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2) i j=
      c30rGlobalSharpTensor Qe s p (c s i • D (eAxis i)) (c s j • D (eAxis j)) at source
    rw [gg,potential] at source
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at source
    calc
      v s y i j=c s j*(c s i*G s y i j):=source
      _=c s i*c s j*G s y i j:=by ring
  have cz(s:ℝ)(hs:s∈Icc δ 1)(i:Ix4):δ≤c s i:=by
    have sp:=dp.trans_le hs.1
    have l1:=(c30r_real_sharp_length_unit_is_actual_normalizer s sp hs.2).1
    cases i using Fin.cases
    · have l:s≤2*s/(1+s):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr hs.2)])
      change δ≤c30rAFSharpLengthUnit s*(2*s/(1+s))
      exact hs.1.trans (l.trans (le_mul_of_one_le_left (sp.le.trans l) l1))
    · simpa only [c,c30rAFSharpUnit,Fin.succ_ne_zero,if_false,mul_one] using ((hs.1.trans hs.2).trans l1)
  have sym(s:ℝ)(y:SpaceModel)(ya:Ra<‖y‖):(v s y).transpose=v s y:=by
    have met:=(read y ya).2.1
    apply c30r_real_normalized_sharp_matrix_is_symmetric
    ext a b
    rw [Matrix.transpose_apply,←met b a,←met a b]
    exact actualMetric_symmetry H.g H.lorentz _ _ _
  have regular(l:Option (Ix3×Ix3)):
      ∃ R≥1,∃ A≥0,∀s∈Icc δ 1,
        let g:=fun y=>originalHarmonicRegularAFEntry l (s,f y)
        ContDiffOn ℝ ∞ g (restActualExteriorOpen R) ∧
        ∀y:SpaceModel,R<‖y‖→‖iteratedFDeriv ℝ n g y‖≤A/‖y‖^(n+1):=by
    obtain ⟨R,R1,A,A0,r⟩:=reg l n
    exact ⟨R,(le_max_right _ _).trans R1,A,A0,fun s hs=>⟨(r s hs).1,fun y hy=>((r s hs).2 y hy).2.2 np⟩⟩
  have mixed(i:Ix3):
      ∃ R≥1,∃ A≥0,∀s∈Icc δ 1,
        let g:=fun y=>originalHarmonicFastMixedAFFactor (s,f y)*originalPhysicalAFBookMetric (f y) i.succ 0
        ContDiffOn ℝ ∞ g (restActualExteriorOpen R) ∧
        ∀y:SpaceModel,R<‖y‖→‖iteratedFDeriv ℝ n g y‖≤A/‖y‖^(n+1):=by
    obtain ⟨R,R1,A,A0,r⟩:=mix i n
    refine ⟨R,(le_max_right _ _).trans R1,A,A0,fun s hs=>⟨(r s hs).1,?_⟩⟩
    intro y hy
    have yp:0<‖y‖:=zero_lt_one.trans ((le_max_right _ _).trans_lt (R1.trans_lt hy))
    have log:actualOuterLogWeight y≤‖y‖:=by
      change 1+Real.log ‖y‖≤‖y‖
      linarith only [Real.log_le_sub_one_of_pos yp]
    calc
      _≤A*actualOuterLogWeight y/‖y‖^(n+2):=(r s hs).2 y hy
      _≤A*‖y‖/‖y‖^(n+2):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log A0) (by positivity)
      _=A/‖y‖^(n+1):=by
        rw [show n+2=(n+1)+1 by omega,pow_succ]
        field_simp [yp.ne']
  have field:
      ∃ (w:ℝ→SpaceModel→ℝ) (R A:ℝ),1≤R ∧ 0≤A ∧
        (∀s∈Icc δ 1,ContDiffOn ℝ ∞ (w s) (restActualExteriorOpen R) ∧
          ∀y:SpaceModel,R<‖y‖→‖iteratedFDeriv ℝ n (w s) y‖≤A/‖y‖^(n+1)) ∧
        ∀s∈Icc δ 1,∀y:SpaceModel,Ra<‖y‖→Rb<‖y‖→v s y i j=w s y:=by
    obtain ⟨_,_,_,_,_,slots⟩:=
      the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization
    cases i using Fin.cases <;> cases j using Fin.cases
    · obtain ⟨R,hr,A,ha,r⟩:=regular none
      exact ⟨fun s y=>originalHarmonicRegularAFEntry none (s,f y),R,A,hr,ha,r,fun s hs y _ hy=>(slots (s,f y) (room y hy s hs).1).1⟩
    · rename_i j
      obtain ⟨R,hr,A,ha,r⟩:=mixed j
      refine ⟨fun s y=>originalHarmonicFastMixedAFFactor (s,f y)*originalPhysicalAFBookMetric (f y) j.succ 0,R,A,hr,ha,r,?_⟩
      intro s hs y ya yb
      exact (congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a j.succ 0) (sym s y ya)).trans
        ((slots (s,f y) (room y yb s hs).1).2.2 j)
    · rename_i i
      obtain ⟨R,hr,A,ha,r⟩:=mixed i
      exact ⟨fun s y=>originalHarmonicFastMixedAFFactor (s,f y)*originalPhysicalAFBookMetric (f y) i.succ 0,R,A,hr,ha,r,
        fun s hs y _ hy=>(slots (s,f y) (room y hy s hs).1).2.2 i⟩
    · rename_i i j
      obtain ⟨R,hr,A,ha,r⟩:=regular (some (i,j))
      exact ⟨fun s y=>originalHarmonicRegularAFEntry (some (i,j)) (s,f y),R,A,hr,ha,r,
        fun s hs y _ hy=>(slots (s,f y) (room y hy s hs).1).2.1 i j⟩
  obtain ⟨w,R,A,hr,ha,rr,wr⟩:=field
  let S:=max R (max Ra Rb)
  refine ⟨S,hr.trans (le_max_left _ _),(δ^2)⁻¹*A,by positivity,?_⟩
  intro s hs g
  let d:=c s i*c s j
  have dp₀:0<d:=mul_pos (dp.trans_le (cz s hs i)) (dp.trans_le (cz s hs j))
  have dle:δ^2≤d:=by rw [pow_two];exact mul_le_mul (cz s hs i) (cz s hs j) dp.le (dp.trans_le (cz s hs i)).le
  let L:ℝ→L[ℝ]ℝ:=d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have Le(q:ℝ):L q=d⁻¹*q:=rfl
  have Lbound:‖L‖≤(δ^2)⁻¹:=by
    apply L.opNorm_le_bound (by positivity)
    intro q
    rw [Le,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr dp₀),←Real.norm_eq_abs]
    have invs:d⁻¹≤(δ^2)⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos dp) dle
    exact mul_le_mul_of_nonneg_right invs (norm_nonneg _)
  have xR(y:SpaceModel)(hy:y∈restActualExteriorOpen S):R<‖y‖:=(le_max_left _ _).trans_lt hy
  have compare(y:SpaceModel)(hy:y∈restActualExteriorOpen S):g y=(L∘w s) y:=by
    have ay:Ra<‖y‖:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt hy
    have by':Rb<‖y‖:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hy
    have ex:w s y=d*g y:=(wr s hs y ay by').symm.trans (cv s hs y ay by' i j)
    change g y=L (w s y)
    rw [Le,ex]
    field_simp [dp₀.ne']
  have wc:ContDiffOn ℝ ∞ (w s) (restActualExteriorOpen S):=(rr s hs).1.mono xR
  refine ⟨(L.contDiff.comp_contDiffOn wc).congr compare,?_⟩
  intro y hy
  have event:g=ᶠ[𝓝 y]L∘w s:=((rest_actual_exterior_isOpen S).eventually_mem hy).mono compare
  have J:(iteratedFDeriv ℝ n g y)=(iteratedFDeriv ℝ n (L∘w s) y):=
    (event.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds
  have sm:ContDiffAt ℝ ∞ (w s) y:=wc.contDiffAt ((rest_actual_exterior_isOpen S).mem_nhds hy)
  have q:0<‖y‖:=zero_lt_one.trans ((hr.trans (le_max_left _ _)).trans_lt hy)
  rw [J]
  calc
    _≤‖L‖*‖iteratedFDeriv ℝ n (w s) y‖:=L.norm_iteratedFDeriv_comp_left sm (by simp)
    _≤(δ^2)⁻¹*(A/‖y‖^(n+1)):=
      mul_le_mul Lbound ((rr s hs).2 y (xR y hy)) (norm_nonneg _) (by positivity)
    _=(δ^2)⁻¹*A/‖y‖^(n+1):=by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_sharp_cartesian_four_matrix_is_smooth_and_keeps_its_measured_uniform_spatial_derivative_rate_at_every_positive_order
