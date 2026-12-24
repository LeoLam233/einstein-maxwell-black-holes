import integration_tod3.RestActualNativeGraphProductShear
import integration_tod3.RestActualNativeProductElectrovac
import integration_tod3.RestActualNativeGraphTrueQuadratic
import integration_tod3.RestActualFoliationFromOneGraph

/-! From one real global graph and the manuscript's actual local
maximal-flux equation, every native orbit window gets its actual
maximal foliation with the same physical metric, field, and graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (B : MetricField M) :
    let U := restActualGraphProjection ⁻¹' e.target
    let E := restMassActualOriginalGraphGlobalProduct W u
    let v := fun y=>c⁻¹*u (e.symm y)
    let ψ := restActualGraphTimeShear v
    let s := fun z=>(restMassActualProductChartRead W e c z).val
    let s' := fun z=>(restMassActualProductChartRead E e c z).val
    let σ := fun q=>(W (u q,q)).val
    let G := actualCoordinatePull ψ (restMassActualNativeSpacetimeTensorPull s B)
    EqOn G (restMassActualNativeSpacetimeTensorPull s' B) U ∧
      ∀ x∈e.target,restMassPhysicalSpatialBlock G (restTimeWrittenSlice 0 x)=
        restMassActualNativeSpatialSectionPull (σ ∘ e.symm) B x := by
  let U := restActualGraphProjection ⁻¹' e.target
  let E := restMassActualOriginalGraphGlobalProduct W u
  let v := fun y=>c⁻¹*u (e.symm y)
  let ψ := restActualGraphTimeShear v
  let s := fun z=>(restMassActualProductChartRead W e c z).val
  let s' := fun z=>(restMassActualProductChartRead E e c z).val
  let σ := fun q=>(W (u q,q)).val
  let G := actualCoordinatePull ψ (restMassActualNativeSpacetimeTensorPull s B)
  have Uo : IsOpen U := e.open_target.preimage restActualGraphProjection.continuous
  have vC : ContDiffOn ℝ ∞ v e.target := by
    have K : ContMDiffOn NativeSpaceModel RModel ∞ (u ∘ e.symm) e.target :=
      (uC.contMDiffOn (s:=Set.univ)).comp eI (fun _ _=>Set.mem_univ _)
    exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp K)
  have ψC : ContDiffOn ℝ ∞ ψ U := rest_actual_graph_time_shear_smooth v e.target vC
  have ψU (z : SpaceTimeModel) (hz : z∈U) : ψ z∈U := by
    change restActualGraphProjection (restActualGraphTimeShear v z)∈e.target
    rw [rest_mass_actual_graph_time_shear_keeps_true_spatial_projection]
    exact hz
  have sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s U :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth W e c WC eI)
  have s'Eq : s'=s ∘ ψ := by
    funext z
    exact congrArg Subtype.val (rest_mass_actual_graph_global_product_reads_true_local_time_shear
      W u e c c0 z)
  have whole : EqOn G (restMassActualNativeSpacetimeTensorPull s' B) U := by
    intro z hz
    have E := rest_mass_actual_native_full_spacetime_pull_composes s B ψ z
      ((sC (ψ z) (ψU z hz)).contMDiffAt (Uo.mem_nhds (ψU z hz)))
      ((ψC z hz).contDiffAt (Uo.mem_nhds hz))
    rw [s'Eq]
    exact E.symm
  refine ⟨whole,?_⟩
  intro x hx
  let z := restTimeWrittenSlice 0 x
  have hz : z∈U := by
    change restActualGraphProjection (restTimeWrittenSlice 0 x)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact hx
  have hC : MDifferentiableAt NativeSpaceTimeModel STModel s' z := by
    rw [s'Eq]
    have sd := ((sC (ψ z) (ψU z hz)).contMDiffAt (Uo.mem_nhds (ψU z hz))).mdifferentiableAt (by simp)
    have pd : MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel ψ z :=
      (contMDiffAt_iff_contDiffAt.mpr ((ψC z hz).contDiffAt (Uo.mem_nhds hz))).mdifferentiableAt (by simp)
    exact sd.comp z pd
  have eq : s' ∘ restTimeWrittenSlice 0=σ ∘ e.symm := by
    funext y
    exact congrArg Subtype.val (rest_mass_actual_graph_global_product_true_thin_section W u e c y)
  have E := rest_mass_actual_thin_physical_section_is_same_full_spatial_block s' B 0 x hC
  rw [eq] at E
  have R := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>M i.succ j.succ)) (whole hz)
  exact R.trans E.symm

theorem rest_mass_actual_native_graph_produces_true_local_maximal_foliation
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val) :
    let U := restActualGraphProjection ⁻¹' e.target
    let E := restMassActualOriginalGraphGlobalProduct W u
    let v := fun y=>c⁻¹*u (e.symm y)
    let ψ := restActualGraphTimeShear v
    let s := fun z=>(restMassActualProductChartRead W e c z).val
    let s' := fun z=>(restMassActualProductChartRead E e c z).val
    let σ := fun q=>(W (u q,q)).val
    let g := restMassActualNativeSpacetimeTensorPull s H.g
    let F := restMassActualNativeSpacetimeTensorPull s H.F
    (∀ q (a : TangentSpace CutModel q),a≠0→
      0<H.g (σ q) (mfderiv CutModel STModel σ q a) (mfderiv CutModel STModel σ q a)) →
    (∀ x∈e.target,(∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux g
      (restMassActualOriginalWrittenSlope v) (ψ (restTimeWrittenSlice 0 y)) i) x i)=0) →
    ∃ P : RestActualOriginalMaximalFoliation U,
      P.metric=actualCoordinatePull ψ g ∧
      P.lapse=restMassTrueGraphLapse P.metric ∧ P.normal=restMassTrueGraphNormal P.metric ∧
      (∀ z∈U,EinsteinMaxwellAt P.metric (actualCoordinatePull ψ F) z) ∧
      EqOn P.metric (restMassActualNativeSpacetimeTensorPull s' H.g) U ∧
      EqOn (actualCoordinatePull ψ F) (restMassActualNativeSpacetimeTensorPull s' H.F) U ∧
      EqOn (P.spatialMetric 0) (restMassActualNativeSpatialSectionPull (σ ∘ e.symm) H.g) e.target := by
  let U := restActualGraphProjection ⁻¹' e.target
  let E := restMassActualOriginalGraphGlobalProduct W u
  let v := fun y=>c⁻¹*u (e.symm y)
  let ψ := restActualGraphTimeShear v
  let s := fun z=>(restMassActualProductChartRead W e c z).val
  let s' := fun z=>(restMassActualProductChartRead E e c z).val
  let σ := fun q=>(W (u q,q)).val
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  let F := restMassActualNativeSpacetimeTensorPull s H.F
  have sx : ContMDiff CutModel STModel ∞ σ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp (WC.comp (uC.prodMk contMDiff_id))
  change (∀ q (a : TangentSpace CutModel q),a≠0→
      0<H.g (σ q) (mfderiv CutModel STModel σ q a) (mfderiv CutModel STModel σ q a)) →
    (∀ x∈e.target,(∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux g
      (restMassActualOriginalWrittenSlope v) (ψ (restTimeWrittenSlice 0 y)) i) x i)=0) →
    ∃ P : RestActualOriginalMaximalFoliation U,
      P.metric=actualCoordinatePull ψ g ∧
      P.lapse=restMassTrueGraphLapse P.metric ∧ P.normal=restMassTrueGraphNormal P.metric ∧
      (∀ z∈U,EinsteinMaxwellAt P.metric (actualCoordinatePull ψ F) z) ∧
      EqOn P.metric (restMassActualNativeSpacetimeTensorPull s' H.g) U ∧
      EqOn (actualCoordinatePull ψ F) (restMassActualNativeSpacetimeTensorPull s' H.F) U ∧
      EqOn (P.spatialMetric 0) (restMassActualNativeSpatialSectionPull (σ ∘ e.symm) H.g) e.target
  intro sp residual
  obtain ⟨Uo,gC,FC,gS,FA,phys,stat⟩ :=
    rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac W e c c0 WC WI eC eI flow
  have vC : ContDiffOn ℝ ∞ v e.target := by
    have K : ContMDiffOn NativeSpaceModel RModel ∞ (u ∘ e.symm) e.target :=
      (uC.contMDiffOn (s:=Set.univ)).comp eI (fun _ _=>Set.mem_univ _)
    exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp K)
  have ψU (z : SpaceTimeModel) (hz : z∈U) : ψ z∈U := by
    change restActualGraphProjection (restActualGraphTimeShear v z)∈e.target
    rw [rest_mass_actual_graph_time_shear_keeps_true_spatial_projection]
    exact hz
  have sliceU (x : SpaceModel) (hx : x∈e.target) : restTimeWrittenSlice 0 x∈U := by
    change restActualGraphProjection (restTimeWrittenSlice 0 x)∈e.target
    rwa [rest_actual_graph_projection_slice]
  have Whole := rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice W u e c c0 uC WC eI H.g
  have WholeF := rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice W u e c c0 uC WC eI H.F
  have WS := (rest_mass_actual_original_graph_global_product_smooth_both_ways W u uC WC WI)
  have sameFlow : ∀ t q,(E (t,q)).val=H.flow.eval t (E (0,q)).val :=
    rest_mass_actual_graph_global_product_has_same_flow W u flow
  obtain ⟨_,_,_,_,_,_,stat'⟩ :=
    rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac E e c c0 WS.1 WS.2 eC eI sameFlow
  have base (z : SpaceTimeModel) (hz : z∈U) : restTimeWrittenSlice 0 (restActualGraphProjection z)∈U :=
    sliceU _ hz
  have translation (z : SpaceTimeModel) :
      restTimeWrittenSlice 0 (restActualGraphProjection z)+z 0 • eAxis 0=z := by
    rw [rest_mass_actual_written_time_translate_axis_exact,zero_add,
      rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
      rest_mass_actual_written_time_and_space_reconstitute_same_point]
  have rawStat (z : SpaceTimeModel) (hz : z∈U) :
      g (ψ z)=g (ψ (restTimeWrittenSlice 0 (restActualGraphProjection z))) := by
    let x := restActualGraphProjection z
    let b := ψ (restTimeWrittenSlice 0 x)
    have eb : b=restTimeWrittenSlice (v x) x := by
      change restActualGraphTimeShear v (restTimeWrittenSlice 0 x)=_
      rw [rest_actual_graph_time_shear_really_translates,zero_add]
    have ez : ψ z= b+z 0 • eAxis 0 := by
      have zz : z=restTimeWrittenSlice (z 0) x := by
        unfold x
        rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
          rest_mass_actual_written_time_and_space_reconstitute_same_point]
      calc
        ψ z=ψ (restTimeWrittenSlice (z 0) x) := congrArg ψ zz
        _=restTimeWrittenSlice (z 0+v x) x := rest_actual_graph_time_shear_really_translates _ _ _
        _=b+z 0 • eAxis 0 := by rw [eb,rest_mass_actual_written_time_translate_axis_exact,add_comm]
    have Z := (stat b (ψU _ (base z hz)) (z 0)).1
    change g (b+z 0 • eAxis 0)=g b at Z
    exact (congrArg g ez).trans Z
  have SP (z : SpaceTimeModel) (hz : z∈U) (a : Ix3→ℝ) (a0 : a≠0) :
      0<spinPhysicalQuadratic
        (restMassPhysicalSpatialBlock (actualCoordinatePull ψ g) z) a := by
    let x := restActualGraphProjection z
    let b := restTimeWrittenSlice 0 x
    have statZ := (stat' b (base z hz) (z 0)).1
    have tf : b+z 0 • eAxis 0=z := translation z
    rw [tf] at statZ
    have M : actualCoordinatePull ψ g z=actualCoordinatePull ψ g b :=
      (Whole.1 hz).trans (statZ.trans (Whole.1 (base z hz)).symm)
    have S : restMassPhysicalSpatialBlock (actualCoordinatePull ψ g) z=
        restMassActualNativeSpatialSectionPull (σ ∘ e.symm) H.g x := by
      have S₁ := congrArg (fun b : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>b i.succ j.succ)) M
      exact S₁.trans (Whole.2 x hz)
    rw [S]
    exact rest_mass_actual_native_chart_true_gram_positive_of_spacelike σ H.g e x hz eC eI sx sp a a0
  obtain ⟨P,PG,PN,Pn,eq⟩ := rest_mass_actual_original_maximal_foliation_produced_from_one_graph
    g F U U Uo Uo v e.target e.open_target vC (fun _ h=>h) (fun _ h=>ψU _ h) 0 base rawStat
    gC FC gS (fun z _=>FA z) (fun z hz=>(phys z hz).1) (fun z hz=>(phys z hz).2) SP
    (fun x hx=>residual x (by
      change restActualGraphProjection (restTimeWrittenSlice 0 x)∈e.target at hx
      rwa [rest_actual_graph_projection_slice] at hx))
  refine ⟨P,PG,PN,Pn,eq,PG.symm ▸ Whole.1,WholeF.1,?_⟩
  intro x hx
  change restMassPhysicalSpatialBlock P.metric (restTimeWrittenSlice 0 x)=_
  rw [PG]
  exact Whole.2 x hx

#print axioms rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice
#print axioms rest_mass_actual_native_graph_produces_true_local_maximal_foliation
end
end EMClassification.Tod3.RestHarmonic
