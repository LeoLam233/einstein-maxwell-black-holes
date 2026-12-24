import integration_tod3.RestActualGraphNativeAdaptedLapse
import integration_tod3.StationaryActualGenericChartMetric
import integration_tod3.RestActualOriginalMaxGraphFluxPull

/-! On the original stationary end the adapted chart is an actual
four-dimensional chart, and its time derivative is the original
Killing direction with the true positive scale. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity
    (B G : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (h : DifferentiableAt ℝ f x)
    (E : G x=actualCoordinatePull f B x) (D : (G x).det≠0) :
    Function.Surjective (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  have J : actualChartJacobian f x=fluxTransferMatrix L := by
    ext i j
    rw [actual_axis_jacobian _ _ h,fluxTransferMatrix_apply]
  have d : L.det≠0 := by
    rw [←fluxTransferMatrix_det,←J]
    intro c
    apply D
    rw [E,actualCoordinatePull,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,c,zero_mul,mul_zero]
  have K : LinearMap.ker L.toLinearMap=⊥ := by
    by_contra n
    exact d (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr n)
  exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp K)

theorem rest_mass_actual_harmonic_true_graph_projection_eq_spatial
    (z : SpaceTimeModel) :
    restActualGraphProjection z=normOriginalRestDensitySpatialCL z := by
  let y := normOriginalRestDensitySpatialCL z
  have E : restTimeWrittenSlice (z 0) y=z :=
    rest_mass_actual_written_time_and_space_reconstitute_same_point z
  conv_lhs => rw [←E]
  exact rest_actual_graph_projection_slice (z 0) y

theorem rest_mass_actual_harmonic_graph_shear_maps_whole_same_tube
    (v : SpaceModel→ℝ) (R : ℝ) :
    MapsTo (restActualGraphTimeShear v) (normActualRestPhysicalFarCoordinates R)
      (normActualRestPhysicalFarCoordinates R) := by
  intro x hx
  change R<‖normOriginalRestDensitySpatialCL (restActualGraphTimeShear v x)‖
  rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
    rest_mass_actual_graph_time_shear_keeps_true_spatial_projection,
    rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
  exact hx

theorem rest_mass_actual_graph_stationary_tube_has_true_connection
    {R : ℝ} (C : RestActualStationaryChart (normActualRestPhysicalFarCoordinates R))
    (v : SpaceModel→ℝ) (V : Set SpaceModel) (Vo : IsOpen V)
    (h : ContDiffOn ℝ ∞ v V) (x : SpaceTimeModel)
    (hx : x∈normActualRestPhysicalFarCoordinates R) (hV : restActualGraphProjection x∈V) :
    let G := restActualOriginalAdaptedMetric C v
    MetricConnectionAt G x ∧ (G x).det<0 := by
  let U := normActualRestPhysicalFarCoordinates R ∩ restActualGraphProjection ⁻¹' V
  let ψ := restActualGraphTimeShear v
  let G := restActualOriginalAdaptedMetric C v
  have Uo : IsOpen U := C.isOpen.inter (Vo.preimage restActualGraphProjection.continuous)
  have hψ := (rest_actual_graph_time_shear_smooth v V h).mono (inter_subset_right :
    U⊆restActualGraphProjection ⁻¹' V)
  have μ : MapsTo ψ U (normActualRestPhysicalFarCoordinates R) :=
    fun x hx=>rest_mass_actual_harmonic_graph_shear_maps_whole_same_tube v R hx.1
  have D (w : SpaceTimeModel) (hw : w∈U) : (G w).det<0 := by
    have DV := ((h _ hw.2).contDiffAt (Vo.mem_nhds hw.2)).differentiableAt (by simp)
    have J : (actualChartJacobian ψ w).det=1 := by
      rw [rest_actual_graph_time_shear_true_Jacobian v w DV,norm_rest_actual_shear_det]
    exact actual_coordinatePull_negative_det C.metric ψ w (C.negativeDet _ (μ hw))
      (isUnit_iff_ne_zero.mpr (by rw [J]; exact one_ne_zero))
  have GS (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>G w i j) U :=
    actual_coordinatePull_smoothOn C.metric ψ U _ Uo hψ μ C.metricSmooth i j
  have S (w : SpaceTimeModel) : (G w).transpose=G w := by
    unfold G restActualOriginalAdaptedMetric actualCoordinatePull
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [C.symmetric,mul_assoc]
  exact ⟨actual_genericChartMetricConnectionAt G U Uo GS
    (fun w i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (S w))
      (fun w hw=>(D w hw).ne) x ⟨hx,hV⟩,D x ⟨hx,hV⟩⟩

theorem rest_mass_actual_adapted_graph_time_axis_is_unshifted_before_chart
    (v : SpaceModel→ℝ) (x : SpaceTimeModel)
    (hv : DifferentiableAt ℝ v (restActualGraphProjection x)) :
    fderiv ℝ (restActualGraphTimeShear v) x (eAxis 0)=eAxis 0 := by
  let W := v ∘ restActualGraphProjection
  have D : HasFDerivAt W ((fderiv ℝ v (restActualGraphProjection x)).comp
      restActualGraphProjection) x :=
    hv.hasFDerivAt.comp x restActualGraphProjection.hasFDerivAt
  have S := (hasFDerivAt_id x).add (D.smul_const (eAxis 0))
  change HasFDerivAt (restActualGraphTimeShear v) _ x at S
  rw [S.fderiv]
  change eAxis 0+(fderiv ℝ v (restActualGraphProjection x) (restActualGraphProjection (eAxis 0))) • eAxis 0=eAxis 0
  rw [rest_actual_graph_projection_axis0,map_zero,zero_smul,add_zero]

#print axioms rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity
#print axioms rest_mass_actual_harmonic_true_graph_projection_eq_spatial
#print axioms rest_mass_actual_harmonic_graph_shear_maps_whole_same_tube
#print axioms rest_mass_actual_graph_stationary_tube_has_true_connection
#print axioms rest_mass_actual_adapted_graph_time_axis_is_unshifted_before_chart
end
end EMClassification.Tod3.RestHarmonic
