import integration_tod3.RestActualGraphWrittenHeight
import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas
import integration_tod3.RestActualOriginalGraphFarProduced
import integration_tod3.StationaryActualAffineChartTensor

/-! The native induced metric of the actual DOC graph is literally the
spatial block of the adapted harmonic spacetime metric, even if the
graph's physical time tends to infinity along the end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem rest_mass_actual_spatial_pull_compose_with_true_spacetime_map
    (f : SpaceTimeModel→SpaceTimeModel) (P : SpaceModel→SpaceTimeModel)
    (B : Cov2) (x : SpaceModel) (hf : DifferentiableAt ℝ f (P x))
    (hP : DifferentiableAt ℝ P x) :
    restMassActualSpatialPullTwo (f ∘ P) B x=
      restMassActualSpatialPullTwo P (actualCoordinatePull f B) x := by
  let z := restTimeWrittenSlice 0 x
  let k := P ∘ restActualGraphProjection
  have qz : restActualGraphProjection z=x := rest_actual_graph_projection_slice 0 x
  have kz : k z=P x := congrArg P qz
  have hd : DifferentiableAt ℝ k z :=
    (qz.symm ▸ hP).comp z restActualGraphProjection.differentiableAt
  have A := rest_mass_actual_coord_two_pull_comp f k B z (kz.symm ▸ hf) hd
  change restMassPhysicalSpatialBlock (actualCoordinatePull (f ∘ k) B) z=
    restMassPhysicalSpatialBlock (actualCoordinatePull k (actualCoordinatePull f B)) z
  ext i j
  exact congrArg (fun G : Matrix Ix4 Ix4 ℝ=>G i.succ j.succ) A

theorem rest_mass_actual_shear_graph_induced_metric_is_spatial_block
    (B : Cov2) (v : SpaceModel→ℝ) (t : ℝ) (x : SpaceModel)
    (hV : DifferentiableAt ℝ v x) :
    restMassActualSpatialPullTwo (fun y=>restTimeWrittenSlice (t+v y) y) B x=
      restMassPhysicalSpatialBlock (actualCoordinatePull (restActualGraphTimeShear v) B)
        (restTimeWrittenSlice t x) := by
  let z := restTimeWrittenSlice t x
  let k := restActualGraphTimeShear v
  let P := fun y=>restTimeWrittenSlice (t+v y) y
  have qz : restActualGraphProjection z=x := rest_actual_graph_projection_slice t x
  have hK : DifferentiableAt ℝ k z := by
    unfold k restActualGraphTimeShear
    exact differentiableAt_id.add (((qz.symm ▸ hV).comp z
      restActualGraphProjection.differentiableAt).smul (differentiableAt_const (eAxis 0)))
  have F : P=k ∘ restTimeWrittenSlice t := by
    funext y
    exact (rest_actual_graph_time_shear_really_translates v t y).symm
  have T := rest_time_written_slice_hasFDerivAt t x
  have hD := hK.hasFDerivAt.comp x T
  have hPD : DifferentiableAt ℝ P x := F.symm ▸ hD.differentiableAt
  ext i j
  change restMassActualSpatialPullTwo P B x i j=actualCoordinatePull k B z i.succ j.succ
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ hPD,
    actual_coordinatePull_chartB _ _ _ hK,F,hD.fderiv]
  dsimp only [Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [rest_spatial_to_true_axes,rest_spatial_to_true_axes]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_global_graph_section_is_smooth
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
      ContMDiff CutModel STModel ∞ (restMassActualOriginalGraphSection H τ D u) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro hu
  have t : ContMDiff CutModel (RModel.prod CutModel) ∞ (fun q=>(u q,q)) :=
    hu.prodMk contMDiff_id
  exact (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp (D.productSmooth.comp t)

theorem rest_mass_actual_original_graph_native_metric_reads_same_harmonic_adaptation
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) (B : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (u : OrbitSpace H.flow H.outside→ℝ) (x : SpaceModel) (hx : x∈e.target) (hR : R<‖x‖) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel RModel ∞ u →
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
    let h := restMassActualNativeSpatialSectionPull
      (restMassActualOriginalGraphSection H τ D u ∘ e.symm) H.g
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    h x=restMassPhysicalSpatialBlock (restActualOriginalAdaptedMetric C v) (restTimeWrittenSlice τ x) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro eC uC
  let A := restMassActualSameOriginalWholeStationaryShear H τ D R RD
  let C := A.toPhysicalChart
  let s := restMassActualOriginalGraphSection H τ D u ∘ e.symm
  let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
  let P := fun y=>restTimeWrittenSlice (τ+v y) y
  let z := P x
  let p := s x
  let F := restMassActualOriginalHarmonicTailWrittenMap H D.a D.a0 D.m A.inverseChart p
  have E (y : SpaceModel) (hy : y∈e.target) : s y=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart (P y) :=
    rest_mass_actual_original_product_graph_same_harmonic_height_exact H τ D e cut u y hy
  have SC := rest_mass_actual_global_graph_section_is_smooth H τ D u uC
  have sC : ContMDiffOn NativeSpaceModel STModel ∞ s e.target :=
    (SC.contMDiffOn (s:=Set.univ)).comp eC (fun _ _=>mem_univ _)
  have sx := sC.contMDiffAt (e.open_target.mem_nhds hx)
  have src : p∈(extChartAt STModel p).source := mem_extChartAt_source p
  have S : restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart z=p := (E x hx).symm
  have zS : restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart z∈
      (extChartAt STModel p).source := S.symm ▸ src
  have zV : z∈normActualRestPhysicalFarCoordinates R := by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice (τ+v x) x)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact hR
  have rz : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame
      D.a D.a0 D.m).symm (A.inverseChart z))).2‖ := by
    have S₀ := (D.simultaneousCut x (B.trans_lt hR)).2.1
    have T := rest_mass_actual_harmonic_physical_time_shift_preserves_exact_raw_spatial_label H τ D
      (restTimeWrittenSlice τ x) (v x)
    rw [rest_mass_actual_written_time_translate_axis_exact] at T
    change H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame
      D.a D.a0 D.m).symm (D.A.inverseChart (restTimeWrittenSlice (τ+v x) x)))).2‖
    rw [T]
    exact S₀
  have X := rest_mass_actual_original_harmonic_tail_native_lens_fields H D.a D.a0 D.m A p z zV rz zS
  have G : C.metric z=actualCoordinatePull F (coordTensor H.g p) z := by
    rw [A.physical_chart_is_literal.1,D.preMetric]
    exact X.2.2.2 H.g H.metric_stationary
  have FE : (extChartAt STModel p ∘ s)=ᶠ[𝓝 x](F ∘ P) := by
    filter_upwards [e.open_target.eventually_mem hx] with y hy
    change (extChartAt STModel p) (s y)=(extChartAt STModel p)
      (restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart (P y))
    rw [E y hy]
  have vC := rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D e u eC uC
  have vD := ((vC x hx).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have pD : DifferentiableAt ℝ P x := by
    unfold P restTimeWrittenSlice
    exact (((differentiableAt_const τ).add vD).smul (differentiableAt_const (eAxis 0))).add
      restSpatialToSpaceTime.differentiableAt
  have FD := X.1.differentiableAt (by simp)
  have CP : DifferentiableAt ℝ (F ∘ P) x := FD.comp x pD
  have esD : DifferentiableAt ℝ (extChartAt STModel p ∘ s) x :=
    (CP.hasFDerivAt.congr_of_eventuallyEq FE).differentiableAt
  have R₁ : restMassActualSpatialPullTwo (extChartAt STModel p ∘ s) (coordTensor H.g p) x=
      restMassActualSpatialPullTwo (F ∘ P) (coordTensor H.g p) x := by
    ext i j
    rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ esD,
      rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ CP,FE.self_of_nhds,FE.fderiv_eq]
  have R₂ : restMassActualSpatialPullTwo P (actualCoordinatePull F (coordTensor H.g p)) x=
      restMassActualSpatialPullTwo P C.metric x := by
    ext i j
    rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ pD,
      rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ pD]
    unfold chartB
    rw [←G]
  change restMassActualNativeSpatialSectionPull s H.g x=
    restMassPhysicalSpatialBlock (actualCoordinatePull (restActualGraphTimeShear v) C.metric)
      (restTimeWrittenSlice τ x)
  calc
    _=restMassActualSpatialPullTwo (extChartAt STModel p ∘ s) (coordTensor H.g p) x := by
      ext i j
      exact rest_mass_actual_native_section_reads_in_any_ambient_chart s H.g x p sx src i j
    _=restMassActualSpatialPullTwo (F ∘ P) (coordTensor H.g p) x := R₁
    _=restMassActualSpatialPullTwo P (actualCoordinatePull F (coordTensor H.g p)) x :=
      rest_mass_actual_spatial_pull_compose_with_true_spacetime_map F P _ x FD pD
    _=restMassActualSpatialPullTwo P C.metric x := R₂
    _=_ := rest_mass_actual_shear_graph_induced_metric_is_spatial_block C.metric v τ x vD

#print axioms rest_mass_actual_spatial_pull_compose_with_true_spacetime_map
#print axioms rest_mass_actual_shear_graph_induced_metric_is_spatial_block
#print axioms rest_mass_actual_global_graph_section_is_smooth
#print axioms rest_mass_actual_original_graph_native_metric_reads_same_harmonic_adaptation
end
end EMClassification.Tod3.RestHarmonic
