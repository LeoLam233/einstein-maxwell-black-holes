import integration_tod3.RestActualNativeProductCoordinates
import integration_tod3.RestActualNativeProductAdaptChain

/-! Two actual B charts of the *same* stationary product (including
a product re-centered on a real graph) have the same time function.
Their spatial rechart transports the actual original tensors. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def restMassActualNativeProductRechart
    (a b : OpenPartialHomeomorph Y SpaceModel) (z : SpaceTimeModel) : SpaceTimeModel :=
  restTimeWrittenSlice (z 0) (b (a.symm (restActualGraphProjection z)))

def restMassActualNativeProductRechartDomain
    (a b : OpenPartialHomeomorph Y SpaceModel) : Set SpaceTimeModel :=
  restActualGraphProjection ⁻¹' (a.target∩a.symm ⁻¹' b.source)

theorem rest_mass_actual_true_product_rechart_clock_and_tensor
    (W : ℝ×Y≃H.actualOutsideOpen) (a b : OpenPartialHomeomorph Y SpaceModel) (c : ℝ)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (aI : ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target)
    (bC : ContMDiffOn CutModel NativeSpaceModel ∞ b b.source)
    (bI : ContMDiffOn NativeSpaceModel CutModel ∞ b.symm b.target) :
    let f := restMassActualNativeProductRechart a b
    let U := restMassActualNativeProductRechartDomain a b
    let V := restActualGraphProjection ⁻¹' b.target
    let s := fun x=>(restMassActualProductChartRead W a c x).val
    let s' := fun x=>(restMassActualProductChartRead W b c x).val
    IsOpen U ∧ U⊆restActualGraphProjection ⁻¹' a.target ∧ MapsTo f U V ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ z : SpaceTimeModel,f z 0=z 0) ∧
      EqOn s (s' ∘ f) U ∧ ∀ B : MetricField M,
      EqOn (restMassActualNativeSpacetimeTensorPull s B)
        (actualCoordinatePull f (restMassActualNativeSpacetimeTensorPull s' B)) U := by
  let E := a.target∩a.symm ⁻¹' b.source
  let U := restMassActualNativeProductRechartDomain a b
  let V := restActualGraphProjection ⁻¹' b.target
  let f := restMassActualNativeProductRechart a b
  let s := fun x=>(restMassActualProductChartRead W a c x).val
  let s' := fun x=>(restMassActualProductChartRead W b c x).val
  have Eo : IsOpen E := a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have Uo : IsOpen U := Eo.preimage restActualGraphProjection.continuous
  have Vo : IsOpen V := b.open_target.preimage restActualGraphProjection.continuous
  have into (z : SpaceTimeModel) (hz : z∈U) : f z∈V := by
    change restActualGraphProjection (restTimeWrittenSlice (z 0) (b (a.symm (restActualGraphProjection z))))∈b.target
    rw [rest_actual_graph_projection_slice]
    exact b.map_source hz.2
  have coord (z : SpaceTimeModel) : f z 0=z 0 := (rest_time_written_slice_reads _ _ (0:Ix3)).1
  have rest (z : SpaceTimeModel) :
      restActualGraphProjection (f z)=b (a.symm (restActualGraphProjection z)) :=
    rest_actual_graph_projection_slice _ _
  have read (z : SpaceTimeModel) (hz : z∈U) : s z=(s' ∘ f) z := by
    change (W (c*z 0,a.symm (restActualGraphProjection z))).val=
      (W (c*f z 0,b.symm (restActualGraphProjection (f z)))).val
    rw [coord,rest,b.left_inv hz.2]
  have TC : ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ (b ∘ a.symm) E :=
    bC.comp (aI.mono inter_subset_left) (fun _ hz=>hz.2)
  have PC : ContDiffOn ℝ ∞ (b ∘ a.symm ∘ restActualGraphProjection) U :=
    (contMDiffOn_iff_contDiffOn.mp TC).comp restActualGraphProjection.contDiff.contDiffOn (fun _ h=>h)
  have RC : ContDiff ℝ ∞ (fun z : SpaceTimeModel=>z 0 • eAxis 0) :=
    (axisRead 0).contDiff.smul contDiff_const
  have fC : ContDiffOn ℝ ∞ f U :=
    RC.contDiffOn.add (restSpatialToSpaceTime.contDiff.comp_contDiffOn PC)
  have sC₀ : ContMDiffOn NativeSpaceTimeModel STModel ∞ (restMassActualProductChartRead W b c) V :=
    rest_mass_actual_product_chart_read_smooth W b c WC bI
  have sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s' V :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn sC₀
  refine ⟨Uo,fun _ h=>h.1,fun _ h=>into _ h,fC,coord,fun _ h=>read _ h,?_⟩
  intro B z hz
  have g : s=ᶠ[𝓝 z](s' ∘ f) := (Uo.eventually_mem hz).mono (fun y hy=>read y hy)
  have Sd := ((sC (f z) (into z hz)).contMDiffAt (Vo.mem_nhds (into z hz)))
  have Fd := ((fC z hz).contDiffAt (Uo.mem_nhds hz))
  have L : restMassActualNativeSpacetimeTensorPull s B z=
      restMassActualNativeSpacetimeTensorPull (s' ∘ f) B z := by
    ext i j
    change B (s z) (mfderiv NativeSpaceTimeModel STModel s z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel s z (eAxis j))=_
    rw [g.self_of_nhds,g.mfderiv_eq]
    rfl
  exact L.trans (rest_mass_actual_native_full_spacetime_pull_composes s' B f z Sd Fd)

#print axioms rest_mass_actual_true_product_rechart_clock_and_tensor
end
end EMClassification.Tod3.RestHarmonic
