import integration_tod3.RestActualNativeProductElectrovac
import integration_tod3.RestActualWholeTubeSameCritical

/-! On the selected cofinal chart, the true global DOC product and
the same harmonic coordinates produce literally the same stationary
metric. Their only time change is one constant origin shift. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_native_product_reads_same_harmonic_physical_points
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (z : SpaceTimeModel) (hz : restActualGraphProjection z∈e.target) :
    (restMassActualProductChartRead D.product e D.a⁻¹ z).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (z+τ • eAxis 0) := by
  let y := restActualGraphProjection z
  let t := D.a⁻¹*z 0
  have atime : D.a*t=z 0 := by
    unfold t
    rw [←mul_assoc,mul_inv_cancel₀ D.a0.ne',one_mul]
  have Z : restTimeWrittenSlice τ y+(D.a*t) • eAxis 0=z+τ • eAxis 0 := by
    rw [atime,rest_mass_actual_written_time_translate_axis_exact]
    have W : restTimeWrittenSlice (z 0) y=z := by
      unfold y
      rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
        rest_mass_actual_written_time_and_space_reconstitute_same_point]
    conv_rhs => rw [←W,rest_mass_actual_written_time_translate_axis_exact,add_comm]
  change (D.product (t,e.symm y)).val=_
  rw [D.flow,cut y hz,←Z]
  exact (rest_mass_actual_same_harmonic_physical_point_translates_by_true_flow H τ D
    (restTimeWrittenSlice τ y) t).symm

theorem rest_mass_actual_native_product_metric_reads_same_harmonic_fields
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) (RP : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let U := (restActualGraphProjection ⁻¹' e.target)∩normActualRestPhysicalFarCoordinates R
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
    let g := restMassActualNativeSpacetimeTensorPull (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
    EqOn g C.metric U := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro eC
  let B := restMassActualSameOriginalWholeStationaryShear H τ D R RD
  let C := B.toPhysicalChart
  let U := (restActualGraphProjection ⁻¹' e.target)∩normActualRestPhysicalFarCoordinates R
  let s := fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  change EqOn g C.metric U
  intro z hz
  let y := restActualGraphProjection z
  let t := z 0
  let l := fun w : SpaceTimeModel=>w+τ • eAxis 0
  let w := l z
  let a := s z
  let E := extChartAt STModel a
  let f := restMassActualOriginalHarmonicTailWrittenMap H D.a D.a0 D.m B.inverseChart a
  let f₀ := E ∘ s
  have y_t : restTimeWrittenSlice t y=z := by
    unfold t y
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
      rest_mass_actual_written_time_and_space_reconstitute_same_point]
  have ty : restTimeWrittenSlice (τ+t) y=w := by
    unfold w l
    rw [←y_t,rest_mass_actual_written_time_translate_axis_exact,add_comm]
  have base : restTimeWrittenSlice τ y+t • eAxis 0=w := by
    rw [rest_mass_actual_written_time_translate_axis_exact,ty]
  have yR : R<‖y‖ := by
    unfold y
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
    exact hz.2
  have wV : w∈normActualRestPhysicalFarCoordinates R := by
    rw [←ty]
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice (τ+t) y)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (B.inverseChart w))).2‖ := by
    have P := (D.simultaneousCut y (RP.trans_lt yR)).2.1
    have RR := rest_mass_actual_harmonic_physical_time_shift_preserves_exact_raw_spatial_label H τ D
      (restTimeWrittenSlice τ y) t
    rw [base] at RR
    exact RR.symm ▸ P
  have src : restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m B.inverseChart w∈E.source :=
    (rest_mass_actual_native_product_reads_same_harmonic_physical_points H τ D e cut z hz.1) ▸ mem_extChartAt_source a
  have data := rest_mass_actual_original_harmonic_tail_native_lens_fields H D.a D.a0 D.m B a w wV far src
  have met : C.metric w=actualCoordinatePull f (coordTensor H.g a) w := by
    rw [B.physical_chart_is_literal.1,D.preMetric]
    exact data.2.2.2 H.g H.metric_stationary
  have s₀ : ContMDiffOn NativeSpaceTimeModel STModel ∞ s (restActualGraphProjection ⁻¹' e.target) :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth eC)
  have op : IsOpen (restActualGraphProjection ⁻¹' e.target) :=
    e.open_target.preimage restActualGraphProjection.continuous
  have reads : g z=actualCoordinatePull f₀ (coordTensor H.g a) z :=
    rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient s H.g z a
      ((s₀ z hz.1).contMDiffAt (op.mem_nhds hz.1)) (mem_extChartAt_source a)
  have loc : f₀=ᶠ[𝓝 z](f ∘ l) := (op.eventually_mem hz.1).mono
    (fun x hx=>congrArg E (rest_mass_actual_native_product_reads_same_harmonic_physical_points H τ D e cut x hx))
  have ld : HasFDerivAt l (ContinuousLinearMap.id ℝ SpaceTimeModel) z :=
    (hasFDerivAt_id z).add_const _
  have fd : DifferentiableAt ℝ f (l z) := data.1.differentiableAt (by simp)
  have fD : DifferentiableAt ℝ (f ∘ l) z := fd.comp z ld.differentiableAt
  have f₀D : DifferentiableAt ℝ f₀ z := (fD.hasFDerivAt.congr_of_eventuallyEq loc).differentiableAt
  have Jf : actualChartJacobian f₀ z=actualChartJacobian (f ∘ l) z := by
    ext i j
    rw [actual_axis_jacobian _ _ f₀D,actual_axis_jacobian _ _ fD,loc.fderiv_eq]
  have Jl : actualChartJacobian l z=1 := by
    ext i j
    rw [actual_axis_jacobian _ _ ld.differentiableAt,ld.fderiv]
    change axisRead i (eAxis j)=(1:Matrix Ix4 Ix4 ℝ) i j
    simp [axisRead,eAxis,Matrix.one_apply]
  have eqP : actualCoordinatePull f₀ (coordTensor H.g a) z=
      actualCoordinatePull (f ∘ l) (coordTensor H.g a) z := by
    unfold actualCoordinatePull
    rw [Jf,loc.self_of_nhds]
  have take : g z=C.metric w := by
    rw [reads,eqP,rest_mass_actual_coord_two_pull_comp f l _ z fd ld.differentiableAt]
    change (actualChartJacobian l z).transpose*actualCoordinatePull f (coordTensor H.g a) w*
        actualChartJacobian l z=_
    rw [Jl,Matrix.transpose_one,one_mul,mul_one,←met]
  have clock (b : ℝ) (_ : b∈uIcc t (τ+t)) :
      restTimeWrittenSlice b y∈normActualRestPhysicalFarCoordinates R := by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice b y)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have e₁ := rest_actual_graph_original_metric_constant_along_true_time_fiber C y t (τ+t) clock
  rw [ty,y_t] at e₁
  exact take.trans e₁

#print axioms rest_mass_actual_native_product_reads_same_harmonic_physical_points
#print axioms rest_mass_actual_native_product_metric_reads_same_harmonic_fields
end
end EMClassification.Tod3.RestHarmonic
