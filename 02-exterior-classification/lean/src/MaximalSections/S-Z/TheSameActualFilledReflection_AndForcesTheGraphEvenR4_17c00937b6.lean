import C30RTod5TheActualStationaryReflectionTransportsTheTrueGraphPressureAndDivergenceR5
import C30RTod5TheActualClosedFillingMaximalGraphIsUniqueUpToItsOwnAdditiveHeightR5

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [PreconnectedSpace B]

/-- Real local stationary isometry data for the same spatial map
η, with a physical inverse coordinate neighborhood. The tensor
is the same true selected four-tensor, not a covariance claim for
its scalar equation, which will be proved from these data. -/
def C30RTod5TrueStationarySpatialAction
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (η : B→B) : Prop :=
  ContMDiff CutModel CutModel ∞ η ∧
  ∀ (p : B) (x : SpaceModel),x∈(A.chart p).target →
    ∃ (q : B) (O : Set SpaceModel),IsOpen O ∧ x∈O ∧ O⊆(A.chart p).target ∧
      let F := (A.chart q)∘η∘(A.chart p).symm
      ContDiffOn ℝ 2 F O ∧
      (∀ y∈O,F y∈(A.chart q).target ∧ (A.chart q).symm (F y)=η ((A.chart p).symm y) ∧
        (actualSpatialJacobian F y).det≠0) ∧
      ∀ y∈O,
        let J := actualSpatialJacobian F y
        let C := actualFillingStationaryBlock J
        D.metricAt s p (actualFillingNativeADMRead p y)=
          C.transpose*D.metricAt s q (actualFillingNativeADMRead q (F y))*C

private theorem c30rTod5_the_registered_true_volume_current_is_its_exact_original_stationary_flux
    {A : ActualSpatialMetricAtlas B} (R : ActualFillingC2RegisteredGraphData A)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    actualNativeSpatialVolumeCurrent (A.metric p) (R.current.field p) y=
      (fun i=>stationaryGraphSpatialFlux (R.G p) (R.slope p) (R.read p y) i) := by
  funext i
  let ρ := actualHorizontalChartDensity (A.metric p) y
  have rp : 0<ρ := Real.sqrt_pos.mpr (A.metricPositive p y Y)
  change ρ*(stationaryGraphSpatialFlux (R.G p) (R.slope p) (R.read p y) i/ρ)=_
  field_simp [rp.ne']

private theorem c30rTod5_the_registered_zero_is_the_true_native_flux_divergence_in_every_actual_chart
    {A : ActualSpatialMetricAtlas B} (R : ActualFillingC2RegisteredGraphData A)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    R.residual ((A.chart p).symm y)=
      actualSpatialCoordinateDivergence (fun z i=>stationaryGraphSpatialFlux (R.G p) (R.slope p) (R.read p z) i) y/
        actualHorizontalChartDensity (A.metric p) y := by
  let e := A.chart p
  let q := e.symm y
  have qS : q∈e.source := e.symm.map_source Y
  have h := R.residual_reads_actual_written p q qS
  have coord : e q=y := e.right_inv Y
  rw [coord] at h
  rw [h]
  congr 1
  unfold actualSpatialCoordinateDivergence
  apply Finset.sum_congr rfl
  intro i _
  have E : (fun z=>actualNativeSpatialVolumeCurrent (A.metric p) (R.current.field p) z i)=ᶠ[𝓝 y]
      (fun z=>stationaryGraphSpatialFlux (R.G p) (R.slope p) (R.read p z) i) :=
    (e.open_target.eventually_mem Y).mono (fun z Z=>
      congrFun (c30rTod5_the_registered_true_volume_current_is_its_exact_original_stationary_flux R p z Z) i)
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) E.fderiv_eq

/-- The genuinely pulled smooth height satisfies the very same
unprojected equation under the spatial part of an actual stationary
isometry. Neither positivity of its new pressure nor invariance
of a split analytic reference measure is supplied independently. -/
theorem c30rTod5_the_original_stationary_isometry_transports_its_own_filled_zero_to_the_exact_pulled_height
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (η : B→B) (M : C30RTod5TrueStationarySpatialAction A D s η)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (u : B→ℝ) (Uc : ContMDiff CutModel RModel ∞ u)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0) :
    ContMDiff CutModel RModel ∞ (u∘η) ∧ D.pressureAdmissible s (u∘η) ∧
      actualFillingCompactADMPhysicalResidual A D s (u∘η)=0 := by
  let v := u∘η
  have VC : ContMDiff CutModel RModel ∞ v := Uc.comp M.1
  have uc (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (Uc.comp_contMDiffOn (he p))).of_le (by simp)
  have vc (p : B) : ContDiffOn ℝ 2 (v∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (VC.comp_contMDiffOn (he p))).of_le (by simp)
  let R := D.registerSameHeight s u uc P
  have RZ : R.residual=0 :=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual A D R s u rfl rfl rfl).trans Z
  have same (w : B→ℝ) (p : B) (y : SpaceModel) :
      actualFillingNativeGraphSlope A w p (actualFillingNativeADMRead p y)=
        actualGraphVerticalPhysicalSlope (w∘(A.chart p).symm) (actualFillingNativeADMRead p y) := by
    funext i
    exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis (w∘(A.chart p).symm)
      (actualAxisRepack (actualFillingNativeADMRead p y)).2 i).symm
  have solutionAt (p : B) (x : SpaceModel) (X : x∈(A.chart p).target) :
      0<stationaryGraphPressure (D.metricAt s p) (actualFillingNativeGraphSlope A v p)
        (actualFillingNativeADMRead p x) ∧
      actualSpatialCoordinateDivergence (fun y i=>stationaryGraphSpatialFlux (D.metricAt s p)
        (actualFillingNativeGraphSlope A v p) (actualFillingNativeADMRead p y) i) x=0 := by
    obtain ⟨q,O,Oo,xO,OT,fc,Fread,metric⟩ := M.2 p x X
    let F := (A.chart q)∘η∘(A.chart p).symm
    let f := v∘(A.chart p).symm
    let w := u∘(A.chart q).symm
    let r := actualFillingNativeADMRead q
    let r' := actualFillingNativeADMRead p
    let G := D.metricAt s q
    let G' := D.metricAt s p
    let A₀ := fun y i=>stationaryGraphSpatialFlux G (actualGraphVerticalPhysicalSlope w) (r y) i
    let A₁ := fun y i=>stationaryGraphSpatialFlux G' (actualGraphVerticalPhysicalSlope f) (r' y) i
    have Y (y : SpaceModel) (H : y∈O) : F y∈(A.chart q).target := (Fread y H).1
    have uf (y : SpaceModel) (H : y∈O) : DifferentiableAt ℝ w (F y) :=
      ((uc q).contDiffAt ((A.chart q).open_target.mem_nhds (Y y H))).differentiableAt (by norm_num)
    have eq : EqOn f (w∘F) O := fun y Y=>congrArg u (Fread y Y).2.1.symm
    have d (j : B) (y : SpaceModel) (Y : y∈(A.chart j).target) :
        IsUnit (D.metricAt s j (actualFillingNativeADMRead j y)).det :=
      isUnit_iff_ne_zero.mpr (actualFilling_native_ADM_metric_same_negative_and_symmetric D s j y Y).1.ne
    have sym (j : B) (y : SpaceModel) (Y : y∈(A.chart j).target) :
        ((D.metricAt s j (actualFillingNativeADMRead j y))⁻¹).transpose=
          (D.metricAt s j (actualFillingNativeADMRead j y))⁻¹ := by
      exact (actualFilling_native_ADM_metric_same_negative_and_symmetric D s j y Y).2
    have P₀ (y : SpaceModel) (Y₀ : y∈O) :
        0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (r (F y)) := by
      unfold stationaryGraphPressure
      rw [←same u q (F y)]
      exact P q (F y) (Y y Y₀)
    have uc' (i : Ix3) : DifferentiableAt ℝ (fun y=>A₀ y i) (F x) := by
      let U := actualNativeSpatialVolumeCurrent (A.metric q) (R.current.field q)
      have C : ContDiffOn ℝ 1 (fun y=>U y i) (A.chart q).target := by
        change ContDiffOn ℝ 1 (fun y=>actualHorizontalChartDensity (A.metric q) y*R.current.field q y i)
          (A.chart q).target
        have rho : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric q)) (A.chart q).target :=
          (actualMatrix_det_contDiffOn _ (A.metric q) (A.metricSmooth q)).sqrt (fun y Y=>(A.metricPositive q y Y).ne')
        exact (rho.of_le (by simp)).mul (R.current.diff q i)
      have E : (fun y=>A₀ y i)=ᶠ[𝓝 (F x)] (fun y=>U y i) :=
        ((A.chart q).open_target.eventually_mem (Y x xO)).mono (fun y Y=>by
          change A₀ y i=actualNativeSpatialVolumeCurrent (A.metric q) (R.current.field q) y i
          rw [congrFun (c30rTod5_the_registered_true_volume_current_is_its_exact_original_stationary_flux R q y Y) i]
          change stationaryGraphSpatialFlux G (actualGraphVerticalPhysicalSlope w) (r y) i=
            stationaryGraphSpatialFlux G (actualFillingNativeGraphSlope A u q) (r y) i
          unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
          rw [same u q y])
      exact ((C.contDiffAt ((A.chart q).open_target.mem_nhds (Y x xO))).differentiableAt (by norm_num)).congr_of_eventuallyEq E
    obtain ⟨P₁,div⟩ :=
      c30rTod5_the_original_height_pullback_preserves_the_true_pressure_and_transports_its_full_stationary_graph_divergence
        G G' r r' (A.metric q) f w F O x Oo xO fc uf eq
        (fun y _=>by constructor <;>
          simp only [r,r',actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply])
        metric (fun y Y=>(Fread y Y).2.2)
        (fun y X=>d q _ (Y y X)) (fun y X=>sym q _ (Y y X)) (fun y X=>sym p _ (OT X))
        (fun y X=>A.metricPositive q _ (Y y X))
        (((actualMatrix_det_contDiffOn _ (A.metric q) (A.metricSmooth q)).contDiffAt
          ((A.chart q).open_target.mem_nhds (Y x xO))).continuousAt) P₀ uc'
    have eq₀ : (fun y i=>stationaryGraphSpatialFlux G (actualFillingNativeGraphSlope A u q) (r y) i)=A₀ := by
      funext y i
      unfold A₀ stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
      rw [same u q y]
    have eq₁ : (fun y i=>stationaryGraphSpatialFlux G' (actualFillingNativeGraphSlope A v p) (r' y) i)=A₁ := by
      funext y i
      unfold A₁ stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
      rw [same v p y]
    have old := c30rTod5_the_registered_zero_is_the_true_native_flux_divergence_in_every_actual_chart R q (F x) (Y x xO)
    have ρ : 0<actualHorizontalChartDensity (A.metric q) (F x) :=
      Real.sqrt_pos.mpr (A.metricPositive q _ (Y x xO))
    change R.residual ((A.chart q).symm (F x))=
      actualSpatialCoordinateDivergence
        (fun y i=>stationaryGraphSpatialFlux G (actualFillingNativeGraphSlope A u q) (r y) i) (F x)/
        actualHorizontalChartDensity (A.metric q) (F x) at old
    rw [congrFun RZ _,Pi.zero_apply,eq₀] at old
    have old0 : actualSpatialCoordinateDivergence A₀ (F x)=0 :=
      (div_eq_zero_iff.mp old.symm).resolve_right ρ.ne'
    refine ⟨?_,?_⟩
    · have exactP : stationaryGraphPressure G' (actualFillingNativeGraphSlope A v p) (r' x)=
          stationaryGraphPressure G' (actualGraphVerticalPhysicalSlope f) (r' x) := by
        unfold stationaryGraphPressure
        rw [same v p x]
      change 0<stationaryGraphPressure G' (actualFillingNativeGraphSlope A v p) (r' x)
      rw [exactP,P₁]
      exact P₀ x xO
    · rw [eq₁,div,old0,mul_zero]
  have Pv : D.pressureAdmissible s v := fun p y Y=>(solutionAt p y Y).1
  let W := D.registerSameHeight s v vc Pv
  have WZ : W.residual=0 := by
    funext p
    let y := A.chart p p
    have Y := (A.chart p).map_source (A.memSource p)
    have h := c30rTod5_the_registered_zero_is_the_true_native_flux_divergence_in_every_actual_chart W p y Y
    change W.residual ((A.chart p).symm y)=actualSpatialCoordinateDivergence
      (fun z i=>stationaryGraphSpatialFlux (D.metricAt s p) (actualFillingNativeGraphSlope A v p)
        (actualFillingNativeADMRead p z) i) y / actualHorizontalChartDensity (A.metric p) y at h
    rw [(A.chart p).left_inv (A.memSource p),(solutionAt p y Y).2,zero_div] at h
    exact h
  exact ⟨VC,Pv,(c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual
    A D W s v rfl rfl rfl).symm.trans WZ⟩


/-- The actual filled reflection fixes every normalized maximal
height and therefore the underlying unnormalized section as well.
The reflected height is proved to solve before invoking the genuine
stationary flux uniqueness. At the chosen timelike outer orbit both
real Killing conormals give the same time orientation. -/
theorem c30rTod5_the_same_two_physical_copies_and_their_true_signed_reflection_force_the_actual_finite_maximal_graph_even
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (η : B→B)
    (M : C30RTod5TrueStationarySpatialAction A D s η) (inv : Involutive η)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (u : B→ℝ) (Uc : ContMDiff CutModel RModel ∞ u) (P : D.pressureAdmissible s u)
    (Z : actualFillingCompactADMPhysicalResidual A D s u=0)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (outer : ∃ p : B,chartB (D.metricAt s p) (actualFillingNativeADMRead p (A.chart p p))
      (eAxis 0) (eAxis 0)<0) :
    ∀ x,u (η x)=u x := by
  obtain ⟨VC,Pv,VZ⟩ := c30rTod5_the_original_stationary_isometry_transports_its_own_filled_zero_to_the_exact_pulled_height
    A D s η M he u Uc P Z
  have anchor : ∃ p : B,
      let r := actualFillingNativeADMRead p (A.chart p p)
      let G := D.metricAt s p
      0< -chartB G r (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) r)
        (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A (u∘η) p) r) := by
    obtain ⟨p,time⟩ := outer
    let y := A.chart p p
    let r := actualFillingNativeADMRead p y
    let G := D.metricAt s p
    have Y := (A.chart p).map_source (A.memSource p)
    obtain ⟨J,Jg⟩ := Lor p y Y
    have d := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1
    have sym : (G r).transpose=G r := by
      change (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
        D.metricAt s p (actualFillingNativeADMRead p y)
      rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
      unfold actualFillingADMShiftMatrix actualRankMetric
      simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
    have rJ (a b : SpaceTimeModel) : chartB G r a b=graphMinkowskiPair (J a) (J b) :=
      (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G r a b sym).symm.trans (Jg a b)
    exact ⟨p,zero_lt_one.trans_le
      (c30rTod5_one_actual_timelike_stationary_column_orients_both_real_graph_normals
        G r _ _ sym (isUnit_iff_ne_zero.mpr d.ne) J rJ (P p y Y) (Pv p y Y) time)⟩
  have k := c30rTod5_two_true_maximal_heights_on_the_same_closed_filling_and_slope_orientation_differ_by_one_constant
    A D s u (u∘η) Uc VC he hq P Pv Z VZ Lor anchor
  intro x
  have e := k x (η x)
  change u (η x)-u (η (η x))=u x-u (η x) at e
  rw [inv x] at e
  linarith only [e]

#print axioms c30rTod5_the_original_stationary_isometry_transports_its_own_filled_zero_to_the_exact_pulled_height
#print axioms c30rTod5_the_same_two_physical_copies_and_their_true_signed_reflection_force_the_actual_finite_maximal_graph_even
end
end EMClassification.Tod4
