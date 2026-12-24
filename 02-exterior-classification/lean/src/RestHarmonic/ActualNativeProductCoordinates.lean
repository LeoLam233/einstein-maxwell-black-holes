import integration_tod3.RestActualHarmonicAdaptedTube

/-! Write the actual global stationary product on any genuine open
orbit chart. The time scale is explicit and the exact physical
coordinate inverse is read from the same global product. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def restMassActualProductChartRead
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (z : SpaceTimeModel) : H.actualOutsideOpen :=
  W (c*z 0,e.symm (restActualGraphProjection z))

def restMassActualProductChartWrite
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (p : H.actualOutsideOpen) : SpaceTimeModel :=
  restTimeWrittenSlice (c⁻¹*(W.symm p).1) (e (W.symm p).2)

omit [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_product_chart_read_write_exact
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0)
    (z : SpaceTimeModel) (hz : restActualGraphProjection z∈e.target) :
    restMassActualProductChartWrite W e c (restMassActualProductChartRead W e c z)=z := by
  unfold restMassActualProductChartWrite restMassActualProductChartRead
  rw [W.symm_apply_apply,e.right_inv hz,←mul_assoc,inv_mul_cancel₀ c0,one_mul,
    rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
    rest_mass_actual_written_time_and_space_reconstitute_same_point]

omit [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_product_chart_write_read_exact
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0)
    (p : H.actualOutsideOpen) (hp : (W.symm p).2∈e.source) :
    restMassActualProductChartRead W e c (restMassActualProductChartWrite W e c p)=p := by
  unfold restMassActualProductChartWrite restMassActualProductChartRead
  rw [(rest_time_written_slice_reads _ _ (0:Ix3)).1,
    rest_actual_graph_projection_slice,e.left_inv hp,←mul_assoc,mul_inv_cancel₀ c0,one_mul,
    W.apply_symm_apply]

theorem rest_mass_actual_product_chart_read_smooth
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (eC : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target) :
    let U := restActualGraphProjection ⁻¹' e.target
    ContMDiffOn NativeSpaceTimeModel STModel ∞ (restMassActualProductChartRead W e c) U := by
  let U := restActualGraphProjection ⁻¹' e.target
  have C : ContMDiff NativeSpaceTimeModel RModel ∞ (fun z : SpaceTimeModel=>c*z 0) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (axisRead 0).contDiff)
  have P : ContMDiff NativeSpaceTimeModel NativeSpaceModel ∞ restActualGraphProjection :=
    contMDiff_iff_contDiff.mpr restActualGraphProjection.contDiff
  exact (WC.contMDiffOn (s:=Set.univ)).comp
    (C.contMDiffOn.prodMk (eC.comp P.contMDiffOn (fun _ hz=>hz))) (fun _ _=>Set.mem_univ _)

theorem rest_mass_actual_product_chart_write_smooth
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ)
    (WC : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) :
    let V := (fun z : H.actualOutsideOpen=>(W.symm z).2) ⁻¹' e.source
    ContMDiffOn STModel NativeSpaceTimeModel ∞ (restMassActualProductChartWrite W e c) V := by
  let V := (fun z : H.actualOutsideOpen=>(W.symm z).2) ⁻¹' e.source
  have X : ContMDiffOn STModel NativeSpaceModel ∞ (fun p=>e (W.symm p).2) V :=
    eC.comp (contMDiff_snd.comp WC).contMDiffOn (fun _ h=>h)
  have T : ContMDiff STModel RModel ∞ (fun p : H.actualOutsideOpen=>(W.symm p).1) :=
    contMDiff_fst.comp WC
  have uC : ContMDiff RModel NativeSpaceTimeModel ∞ (fun t : ℝ=>(c⁻¹*t) • eAxis 0) :=
    contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have vC : ContMDiff NativeSpaceModel NativeSpaceTimeModel ∞ restSpatialToSpaceTime :=
    contMDiff_iff_contDiff.mpr restSpatialToSpaceTime.contDiff
  exact (uC.comp T).contMDiffOn.add (vC.comp_contMDiffOn X)

omit [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_product_chart_translation_is_original_flow
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val)
    (z : SpaceTimeModel) (t : ℝ) :
    (restMassActualProductChartRead W e c (z+t • eAxis 0)).val=
      H.flow.eval (c*t) (restMassActualProductChartRead W e c z).val := by
  let q := e.symm (restActualGraphProjection z)
  have t0 : (z+t • eAxis 0) 0=z 0+t := by
    change z 0+t*(1:ℝ)=z 0+t
    rw [mul_one]
  have q0 : restActualGraphProjection (z+t • eAxis 0)=restActualGraphProjection z := by
    rw [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]
  unfold restMassActualProductChartRead
  rw [t0,q0,mul_add,flow,flow (c*z 0)]
  change H.flow.eval (c*z 0+c*t) (W (0,q)).val=H.flow.eval (c*t) (H.flow.eval (c*z 0) (W (0,q)).val)
  rw [add_comm (c*z 0),H.flow.add]

#print axioms rest_mass_actual_product_chart_read_write_exact
#print axioms rest_mass_actual_product_chart_write_read_exact
#print axioms rest_mass_actual_product_chart_read_smooth
#print axioms rest_mass_actual_product_chart_write_smooth
#print axioms rest_mass_actual_product_chart_translation_is_original_flow
end
end EMClassification.Tod3.RestHarmonic
