import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
import C30RSeatSpin.OriginalPhysicalTheTrueHarmonicOuterModelGivesItsActualBaseLapseToleranceUniformlyOnTheSamePositiveBandR3
import C30RSeatSpin.OriginalPhysicalTheSameUnitHarmonicChartSuppliesTheTrueComparisonConformalFactorAndItsUniformPositiveBandFalloffR2
import C30RSeatSpin.OriginalPhysicalTheSameUnitHarmonicEndKeepsItsTrueCanonicalFourMatrixUniformlyCloseBeforeThePhysicalGraphIsChosenR2
import C30RSeatSpin.OriginalPhysicalTheSameHarmonicEndAndRetainedFillingPageSupplyTheLiteralStationaryBlockBeforeReadingItsSolvedPressureR2

/-! On the very same original retained positive page and genuine harmonic
far sphere, the target is the native centered comparison lapse. The
original field data alone pay the constant metric and Ernst limits; the
only smallness required of an actually solved graph is its own three
genuine harmonic first derivatives, with no added normal receipt. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

universe uFilled
variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

set_option maxHeartbeats 850000 in
theorem c30rTod5_the_true_harmonic_base_lapse_tolerance_is_chosen_before_any_actual_late_filling_carrier
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit : N.a=1) (qa : N.electric=Qe.a) (qb : N.magnetic=Qe.b) (qψ : N.twist=Qe.ψ)
    (k : OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF : OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere)) (b : ℝ)
    (AF : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF b)
    (δ η : ℝ) (δp : 0<δ) (ηp : 0<η) :
    ∃ R≥max N.productRadius N.cutRadius,∃ ε>0,
      ∀ {B:Type uFilled} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
        (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
        (P : OpenPartialHomeomorph (C30RBase H) B) (q : C30RBase H),
        q∈P.source → q∈k.source → R<‖k q‖ →
        ∀ s∈Icc δ (1:ℝ),
        letI := H.actualOrbitChartedSpace
        let j := A.chart (P q)
        let E := extChartAt CutModel q
        let e := P.symm.trans k
        (∀ r∈P.source,r∈E.source→j (P r)=E r ∧ ∀ t : ℝ,
          (F.nativeSharp s).metricAt 0 (P q) (actualAxisRepack.symm (t,E r))=
            c30rGSharpFromOriginal N Qe q s (actualAxisRepack.symm (t,E r))) →
        ∀ u : B→ℝ, DifferentiableAt ℝ (u∘j.symm) (j (P q)) →
          (∀ i : Ix3,|fderiv ℝ (u∘e.symm) (k q) (endUnitAxis i)|≤ε/2) →
          let L := c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (P q))
          let P₀ := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P q) (u∘j.symm)
          0<P₀ ∧ |L^((1:ℝ)/3)/Real.sqrt P₀-(1+s)/2|<η := by
  obtain ⟨ε,ep,priced⟩ :=
    c30rTod2_a_single_true_harmonic_first_jet_tolerance_controls_the_base_lapse_on_the_entire_fixed_positive_parameter_band
      δ η δp ηp
  obtain ⟨Rg,Rg0,metric⟩ :=
    c30rTod2_the_same_unit_ADM_harmonic_writer_has_its_true_four_matrix_uniformly_close_to_the_original_positive_band_model
      N Qe unit qa qb qψ k eAF b AF δ ε δp ep
  obtain ⟨Rl,_,C,C₀,rate⟩ :=
    c30rTod2_the_same_original_unit_harmonic_ADM_chart_pays_the_true_physical_comparison_L_at_every_original_zero_event
      N Qe unit qa qb qψ k eAF b AF δ δp
  obtain ⟨_,_,_,_,_,_,ks,ki,_⟩ := AF
  let R := max Rg (max Rl (1+C/ε))
  refine ⟨R,Rg0.trans (le_max_left _ _),ε,ep,?_⟩
  intro B _ _ _ A F P q qP qK late s sJ
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro j E e reg u ud small L P₀
  let x := k q
  let z := restTimeWrittenSlice 0 x
  let X := fun w : SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 w).val
  let G := restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z
  let v : Ix3→ℝ := fun i=>fderiv ℝ (u∘e.symm) x (endUnitAxis i)
  have lo : 1+C/ε<‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt late
  have xp : 0<‖x‖ := lt_of_le_of_lt (by linarith only [div_nonneg C₀ ep.le]) lo
  have x0 : k q≠0 := norm_ne_zero_iff.mp xp.ne'
  have lr := rate x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt late) s sJ
  have Le : L=c30rGlobalL Qe s (N.product (0,k.symm x)).val := by
    change c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (P q))=
      c30rTod2OriginalStationaryComparisonL N Qe s (k.symm (k q))
    rw [P.left_inv qP,k.left_inv qK]
  have lsmall : dist L (s*(1+s)/2)<ε := by
    rw [Real.dist_eq,Le]
    refine lr.trans_lt ((div_lt_iff₀ xp).mpr ?_)
    simpa only [mul_comm] using (div_lt_iff₀ ep).mp (show C/ε<‖x‖ by linarith only [lo])
  have msmall : dist G (c30rTod5CanonicalUnitOuterCartesianModel s)<ε :=
    metric x ((le_max_left _ _).trans_lt late) s sJ
  have vs : dist v 0<ε := by
    rw [dist_zero_right]
    have ep₂ : 0≤ε/2 := div_nonneg ep.le (by norm_num)
    have hv : ‖v‖≤ε/2 := (pi_norm_le_iff_of_nonneg ep₂).mpr (fun i=>by
      rw [Real.norm_eq_abs]
      exact small i)
    exact hv.trans_lt (by linarith only [ep])
  obtain ⟨_,_,gp,angle⟩ := priced s sJ G v L msmall vs lsmall
  obtain ⟨eP,eq,df,det,rows⟩ :=
    c30rTod2_the_same_registered_harmonic_point_earns_the_true_centered_native_four_matrix_congruence
      N Qe unit A F P k s q qP qK x0 ks ki reg
  have conv :=
    c30rTod2_the_same_time_preserving_harmonic_chart_reads_the_exact_centered_native_pressure_of_its_actual_filled_graph
      A (F.nativeSharp s) 0 u (P q) e eP G ud df det rows
  rw [show e (P q)=x from eq] at conv
  have Pread : c30rTod2HarmonicOuterWrittenPressure G v=P₀ := conv
  change 0<P₀ ∧ _
  exact ⟨Pread ▸ gp,by
    unfold c30rTod2HarmonicOuterWrittenBaseLapse at angle
    rwa [Pread] at angle⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_harmonic_base_lapse_tolerance_is_chosen_before_any_actual_late_filling_carrier




