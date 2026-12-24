import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3
import C30RSeatEndsTheSameUntruncatedPhysicalHarmonicReceiptSuppliesOneActualMetricMaxwellAndTwistJetStateWithTheTwoDifferentAFWordWeightsR2
import C30RTod5TheActualOuterAnnulusNeedsOnlyItsOwnNonpositiveFluxAndNeverRechartsTheStaticPartOfTheFilledMaximalGraph

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

set_option maxHeartbeats 0 in
/-- The slow overall matrix and the fast mixed covariant row are
the actual columns of the *unrenormalized* original stationary
clock. Exactly the same harmonic chart and ADM receipt supply both. -/
theorem c30rTod5_the_original_unnormalized_clock_has_both_flat_cartesian_price_and_fast_covariant_mixed_row_on_its_own_harmonic_tail
    (D : RestActualOriginalPhysicalEndReceipt H τ) (R : ℝ) (RD : D.cutRadius≤R) (RP : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (et : e.target={y | R<‖y‖})
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∃ (S A B:ℝ),max R 1≤S ∧ 0≤A ∧ 0≤B ∧
      ∀x:SpaceModel,S<‖x‖→∀t:ℝ,
        let G:=restMassActualNativeSpacetimeTensorPull
          (fun z=>(restMassActualProductChartRead D.product e 1 z).val) H.g (restTimeWrittenSlice t x)
        let M:=c30rTod5ActualTimeSpatialBlock (-D.a^2) (1:Matrix Ix3 Ix3 ℝ)
        G.transpose=G ∧ (∀i j,|G i j-M i j|≤A/‖x‖) ∧
          ∀j:Ix3,|G j.succ 0|≤B*actualOuterGraphShiftL2Majorant x:=by
  intro inst he
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=inst
  let M:=c30rTod5ActualTimeSpatialBlock (-D.a^2) (1:Matrix Ix3 Ix3 ℝ)
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
  let F:=restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
  obtain ⟨A,A₀,S,RS,U⟩:=
    c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube D R RD RP e et cut he
  obtain ⟨fs,per,mix,read,_⟩:=
    EMClassification.C30RSeatEnds.the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ D
  have mixed (i:Ix3):∃B R:ℝ,0≤B ∧ ∀x:SpaceModel,R<‖x‖→
      |D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) i.succ 0|≤B*actualOuterLogWeight x/‖x‖^2:=by
    obtain ⟨T,To,B,Bo,P⟩:=mix i []
    refine ⟨B,T,Bo,fun x h=>?_⟩
    have Z:=P x h
    change |originalPhysicalAFBookMetric (physicalHarmonicEndFieldBook H τ D x) i.succ 0|≤B*actualOuterLogWeight x/‖x‖^2 at Z
    rwa [read x] at Z
  choose f l f0 rate using mixed
  let M₀:=∑i:Ix3,f i
  let R₁:=max S (max (Real.exp 1) (∑i:Ix3,max 0 (l i)))
  let c : Ix4→ℝ := Fin.cases D.a (fun _=>1)
  let C₀ := max 1 D.a
  have cp (i : Ix4) : 0<c i := by cases i using Fin.cases <;> simp [c,D.a0]
  have cb (i : Ix4) : c i≤C₀ := by
    cases i using Fin.cases
    · exact le_max_right _ _
    · exact le_max_left _ _
  have C₀p : 0<C₀ := zero_lt_one.trans_le (le_max_left _ _)
  have flat (i j : Ix4) : M i j=c i*c j*originalRestFlatMetric i j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · change -D.a^2=D.a*D.a*(-1)
      ring
    · simp [M,c,c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,(Fin.succ_ne_zero _).symm]
    · simp [M,c,c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,Fin.succ_ne_zero]
    · rename_i i j
      simp [M,c,c30rTod5ActualTimeSpatialBlock,rest_original_flat_spatial_slot,Matrix.one_apply]

  refine ⟨R₁,C₀^2*A,2*D.a*M₀,?_ ,by positivity,by exact mul_nonneg (mul_nonneg (by norm_num) D.a0.le) (Finset.sum_nonneg (fun j _=>f0 j)),?_⟩
  · exact max_le (RS.trans (le_max_left _ _)) ((le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)).trans ((le_max_left _ _).trans (le_max_right S _)))
  intro x xx t G M'
  have xS:S<‖x‖:=(le_max_left _ _).trans_lt xx
  have xr:R<‖x‖:=RS.trans_lt xS
  have xE:Real.exp 1<‖x‖:=((le_max_left _ _).trans (le_max_right S _)).trans_lt xx
  have xp:0<‖x‖:=(Real.exp_pos _).trans xE
  have xt:x∈e.target:=by rw [et];exact xr
  have v (t:ℝ):restTimeWrittenSlice t x∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have E:F (restTimeWrittenSlice (D.a*t) x)=D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x):=by
    have h:=((U x xS (D.a*t)).1).trans
      (rest_actual_graph_original_metric_constant_along_true_time_fiber C x τ (D.a*t) (fun b _=>v b))
    exact h.trans (congrFun (rest_mass_actual_same_original_whole_stationary_chart_literal_fields H τ D R RD).1 _)
  have Gp (i j:Ix4):G i j=c i*c j*F (restTimeWrittenSlice (D.a*t) x) i j:=
    c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns D e he t x xt i j
  refine ⟨?_,?_,?_⟩
  · ext i j
    rw [Matrix.transpose_apply,Gp j i,Gp i j,E]
    have same:=congrArg (fun W:Matrix Ix4 Ix4 ℝ=>W i j)
      (D.A.toPhysicalChart.symmetric (restTimeWrittenSlice τ x))
    rw [Matrix.transpose_apply] at same
    rw [same]
    ring
  · intro i j
    change |G i j-M i j|≤(C₀^2*A)/‖x‖
    rw [Gp,flat,←mul_sub,abs_mul,abs_of_pos (mul_pos (cp i) (cp j)),mul_div_assoc,pow_two]
    exact mul_le_mul (mul_le_mul (cb i) (cb j) (cp j).le C₀p.le) ((U x xS (D.a*t)).2.2.1 i j).1
      (abs_nonneg _) (mul_nonneg C₀p.le C₀p.le)
  · intro j
    have hj:l j<‖x‖:=((le_max_right 0 _).trans
      ((Finset.single_le_sum (fun i _=>le_max_left 0 (l i)) (Finset.mem_univ j)).trans
        ((le_max_right (Real.exp 1) _).trans (le_max_right S _)))).trans_lt xx
    have bj:f j≤M₀:=Finset.single_le_sum (fun i _=>f0 i) (Finset.mem_univ j)
    have log₁:1≤Real.log ‖x‖:=by
      rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) xE.le
    have hn:1<‖x‖:=(Real.one_lt_exp_iff.mpr zero_lt_one).trans xE
    have T:=rate j x hj
    rw [actualOuterLogWeight] at T
    have T₁:|D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) j.succ 0|≤2*M₀*Real.log ‖x‖/‖x‖^2:=by
      apply T.trans
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _≤M₀*(1+Real.log ‖x‖):=mul_le_mul_of_nonneg_right bj (by linarith)
        _≤M₀*(2*Real.log ‖x‖):=mul_le_mul_of_nonneg_left (by linarith) (le_trans (f0 j) bj)
        _=_:=by ring
    have g:G j.succ 0=D.a*D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) j.succ 0:=by
      rw [Gp,E]
      simp [c]
    rw [g,abs_mul,abs_of_pos D.a0,actualOuterGraphShiftL2Majorant,indicator_of_mem (show x∈{y:SpaceModel|1<‖y‖} from hn)]
    rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg xp.le,Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left T₁ D.a0.le).trans_eq (by rw [div_eq_mul_inv];ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_unnormalized_clock_has_both_flat_cartesian_price_and_fast_covariant_mixed_row_on_its_own_harmonic_tail
