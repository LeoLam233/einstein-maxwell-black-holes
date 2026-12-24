import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalHarmonicSpatialMaps
import TOD2_NORM_HARMONIC_ACTUAL_TIME_AXIS_FROM_SAME_SHEAR_GROUP_R3

/-! On the same cofinal spatial end, the original solved harmonic
inverse is freely translatable in physical time. Its whole open
stationary tube has the same genuine metric/F/potentials as the
original chart, not a newly solved or restricted late-time field. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem rest_mass_actual_written_time_translate_axis_exact
    (τ t : ℝ) (y : SpaceModel) :
    restTimeWrittenSlice τ y+t • eAxis 0=restTimeWrittenSlice (τ+t) y := by
  unfold restTimeWrittenSlice
  rw [add_smul]
  abel

theorem rest_mass_actual_written_time_rebase_same_spatial_point
    (τ : ℝ) (x : SpaceTimeModel) :
    x-(x 0-τ) • eAxis 0=restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL x) := by
  have E : restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL x)+(x 0-τ) • eAxis 0=x := by
    rw [rest_mass_actual_written_time_translate_axis_exact,
      show τ+(x 0-τ)=x 0 by ring,rest_mass_actual_written_time_and_space_reconstitute_same_point]
  exact (eq_sub_iff_add_eq.mpr E).symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_same_original_inverse_smooth_on_whole_cofinal_tube
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) (x : SpaceTimeModel) (hx : x∈normActualRestPhysicalFarCoordinates R) :
    let b := restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL x)
    ContDiffAt ℝ ∞ D.A.inverseChart x ∧ fderiv ℝ D.A.inverseChart x=fderiv ℝ D.A.inverseChart b ∧
      0<(actualChartJacobian D.A.inverseChart x).det := by
  intro b
  let t := x 0-τ
  let k := D.A.inverseChart
  let l := fun w : SpaceTimeModel=>w-t • eAxis 0
  have lb : l x=b := rest_mass_actual_written_time_rebase_same_spatial_point τ x
  have bx : b∈D.V := D.cutDomain _ (RD.trans_lt hx)
  have e (z : SpaceTimeModel) : k z=k (l z)+t • eAxis 0 := by
    have E := D.time (l z) t
    change k ((z-t • eAxis 0)+t • eAxis 0)=k (l z)+t • eAxis 0 at E
    rwa [sub_add_cancel] at E
  have eq : k=fun z=>k (l z)+t • eAxis 0 := funext e
  have lS : ContDiffAt ℝ ∞ l x := (contDiff_id.sub contDiff_const).contDiffAt
  have kS : ContDiffAt ℝ ∞ k b := (D.A.inverseSmooth b bx).contDiffAt (D.A.isOpen.mem_nhds bx)
  have K : ContDiffAt ℝ ∞ k (l x) := lb.symm ▸ kS
  have S : ContDiffAt ℝ ∞ k x := eq.symm ▸ (K.comp x lS).add contDiffAt_const
  have lD : HasFDerivAt l (ContinuousLinearMap.id ℝ SpaceTimeModel) x := (hasFDerivAt_id x).sub_const _
  have kD : HasFDerivAt k (fderiv ℝ k b) (l x) := lb.symm ▸ (kS.differentiableAt (by simp)).hasFDerivAt
  have C := ((kD.comp x lD).add_const (t • eAxis 0)).fderiv
  have A : fderiv ℝ k x=fderiv ℝ k b := by
    change fderiv ℝ (fun z=>k (l z)+t • eAxis 0) x=_ at C
    rw [←eq,ContinuousLinearMap.comp_id] at C
    exact C
  have J : actualChartJacobian k x=actualChartJacobian k b := by
    ext i j
    rw [actual_axis_jacobian _ _ (S.differentiableAt (by simp)),
      actual_axis_jacobian _ _ (kS.differentiableAt (by simp)),A]
  refine ⟨S,A,?_⟩
  rw [J]
  exact D.A.positive b bx

def restMassActualSameOriginalWholeStationaryShear
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) :
    RestActualSolvedHarmonicShear D.P (normActualRestPhysicalFarCoordinates R) := by
  let U := normActualRestPhysicalFarCoordinates R
  let k := D.A.inverseChart
  have Uo := norm_actual_rest_physical_far_open R
  have C (x : SpaceTimeModel) (hx : x∈U) :=
    rest_mass_actual_same_original_inverse_smooth_on_whole_cofinal_tube H τ D R RD x hx
  have KC : ContDiffOn ℝ ∞ k U := fun x hx=>(C x hx).1.contDiffWithinAt
  have I : MapsTo k U (normActualRestPhysicalFarCoordinates D.preRadius) := by
    intro x hx
    let b := restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL x)
    let t := x 0-τ
    have bx : b∈D.V := D.cutDomain _ (RD.trans_lt hx)
    have eq : x=b+t • eAxis 0 := by
      rw [rest_mass_actual_written_time_translate_axis_exact,
        show τ+(x 0-τ)=x 0 by ring,rest_mass_actual_written_time_and_space_reconstitute_same_point]
    have B := D.A.inverse_maps bx
    change D.preRadius<‖normOriginalRestDensitySpatialCL (k b)‖ at B
    change D.preRadius<‖normOriginalRestDensitySpatialCL (k x)‖
    have tv : k (b+t • eAxis 0)=k b+t • eAxis 0 := D.time b t
    rw [eq,tv,map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,add_zero]
    exact B
  refine {
    isOpen := Uo
    coordinates := D.A.coordinates
    inverseChart := k
    coordinatesSmooth := D.A.coordinatesSmooth
    inverseSmooth := KC
    inverse_maps := I
    rightInverse := ?_
    positive := fun x hx=>(C x hx).2.2
    time := norm_actual_original_inverse_time_shift_produces_literal_time_column k U Uo KC
      (fun x _=>Filter.Eventually.of_forall (D.time x))
    solved := D.A.solved }
  intro x _
  rw [D.coords]
  exact D.right x

theorem rest_mass_actual_same_original_whole_stationary_chart_literal_fields
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) :
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
    C.metric=D.A.toPhysicalChart.metric ∧ C.faraday=D.A.toPhysicalChart.faraday ∧
      C.electric=D.A.toPhysicalChart.electric ∧ C.magnetic=D.A.toPhysicalChart.magnetic ∧
      C.orientation=D.A.toPhysicalChart.orientation := ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms rest_mass_actual_written_time_translate_axis_exact
#print axioms rest_mass_actual_same_original_inverse_smooth_on_whole_cofinal_tube
#print axioms restMassActualSameOriginalWholeStationaryShear
#print axioms rest_mass_actual_same_original_whole_stationary_chart_literal_fields
end
end EMClassification.Tod3.RestHarmonic
