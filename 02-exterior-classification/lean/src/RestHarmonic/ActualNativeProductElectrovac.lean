import integration_tod3.RestActualNativeProductAmbientWindow
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_REAL_TAIL_ELECTROVAC_R7

/-! A native stationary product on any true B chart carries Einstein–
Maxwell for the original physical tensors. It does not assume the
Killing vector is timelike in the compact core. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ) (c0 : c≠0)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val) :
    let s := fun x=>(restMassActualProductChartRead W e c x).val
    let U := restActualGraphProjection ⁻¹' e.target
    let g := restMassActualNativeSpacetimeTensorPull s H.g
    let F := restMassActualNativeSpacetimeTensorPull s H.F
    IsOpen U ∧ (∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
      ∧ (∀ i j,ContDiffOn ℝ ∞ (fun z=>F z i j) U)
      ∧ (∀ z,(g z).transpose=g z) ∧ (∀ z,(F z).transpose= -F z)
      ∧ (∀ z∈U,(g z).det<0 ∧ EinsteinMaxwellAt g F z)
      ∧ ∀ z∈U,∀ t : ℝ,g (z+t • eAxis 0)=g z ∧ F (z+t • eAxis 0)=F z := by
  let s := fun x=>(restMassActualProductChartRead W e c x).val
  let U := restActualGraphProjection ⁻¹' e.target
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  let F := restMassActualNativeSpacetimeTensorPull s H.F
  have Uo : IsOpen U := e.open_target.preimage restActualGraphProjection.continuous
  have sC₀ : ContMDiffOn NativeSpaceTimeModel STModel ∞ (restMassActualProductChartRead W e c) U :=
    rest_mass_actual_product_chart_read_smooth W e c WC eI
  have sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s U :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn sC₀
  refine ⟨Uo,rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor s H.g H.g_smooth U Uo sC,
    rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor s H.F H.F_smooth U Uo sC,?_,?_,?_,?_⟩
  · intro z
    ext i j
    exact H.norm_original_g_is_symmetric_at_physical_tangents (s z) _ _
  · intro z
    ext i j
    let a := mfderiv NativeSpaceTimeModel STModel s z (eAxis i)
    let b := mfderiv NativeSpaceTimeModel STModel s z (eAxis j)
    have E := H.F_alt (s z) (a+b)
    change H.F (s z) (a+b) (a+b)=0 at E
    rw [map_add] at E
    simp only [_root_.add_apply,map_add] at E
    change H.F (s z) b a= -(H.F (s z) a b)
    linarith only [E,H.F_alt (s z) a,H.F_alt (s z) b]
  · intro z hz
    let a := s z
    let A := extChartAt STModel a
    let f := A ∘ s
    let V := A.target∩A.symm ⁻¹' H.outside
    obtain ⟨X,Xo,zX,_,fC,into,rank,read⟩ := rest_mass_actual_product_native_true_ambient_window
      W e c c0 WC WI eC eI z hz a (mem_extChartAt_source a)
    have VT : V⊆A.target := inter_subset_left
    have Vo : IsOpen V := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) H.actualOutside_isOpen
    have neg (y : SpaceTimeModel) (hy : y∈V) : (coordTensor H.g a y).det<0 :=
      norm_actual_original_coordTensor_metric_det_negative H.g H.lorentz a y (VT hy)
    have dg : (g z).det<0 := by
      change (restMassActualNativeSpacetimeTensorPull s H.g z).det<0
      rw [read H.g zX]
      exact actual_coordinatePull_negative_det (coordTensor H.g a) f z (neg _ (into zX)) (rank z zX)
    refine ⟨dg,?_⟩
    change EinsteinMaxwellAt (restMassActualNativeSpacetimeTensorPull s H.g)
      (restMassActualNativeSpacetimeTensorPull s H.F) z
    apply (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs X Xo _ _ _ _
      (read H.g) (read H.F) z zX).mpr
    exact norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart
      (coordTensor H.g a) (coordTensor H.F a) f X V Xo Vo fC into rank
      (fun i j=>(H.g_smooth a (eAxis i) (eAxis j)).mono VT)
      (fun i j=>(H.F_smooth a (eAxis i) (eAxis j)).mono VT)
      (norm_actual_original_coordTensor_metric_symmetric_of_signature H.g H.lorentz a)
      (fun y _=>norm_actual_original_coordTensor_alternates H.F H.F_alt a y)
      neg (fun y hy=>H.equations a y (VT hy)) z zX
  · intro z hz t
    have ht : z+t • eAxis 0∈U := by
      change restActualGraphProjection (z+t • eAxis 0)∈e.target
      rw [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]
      exact hz
    have zd := ((sC z hz).contMDiffAt (Uo.mem_nhds hz)).mdifferentiableAt (by simp)
    have td := ((sC _ ht).contMDiffAt (Uo.mem_nhds ht)).mdifferentiableAt (by simp)
    have rel : (fun y=>s (y+t • eAxis 0))=ᶠ[𝓝 z](H.flow.eval (c*t) ∘ s) :=
      Filter.Eventually.of_forall (fun y=>rest_mass_actual_product_chart_translation_is_original_flow W e c flow y t)
    exact ⟨rest_mass_actual_native_finite_translation_reads_same_tensor H.flow s H.g H.metric_stationary
      z t c zd td rel,
      rest_mass_actual_native_finite_translation_reads_same_tensor H.flow s H.F H.field_stationary
      z t c zd td rel⟩

#print axioms rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac
end
end EMClassification.Tod3.RestHarmonic
