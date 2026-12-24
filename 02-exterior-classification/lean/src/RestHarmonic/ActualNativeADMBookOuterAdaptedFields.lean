import integration_tod3.RestActualNativeADMBookFullWindows

/-! All true times of the selected cofinal maximal tube have exactly
the harmonic-reference metric composed with that same actual graph
height, and the horizontal block is the h of the same ADM book. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.same_outer_adapted_harmonic_fields
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (r : ℝ) (hl : K.late.R≤r) (hp : D.productRadius≤r) (hc : D.cutRadius≤r) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
    ∀ z : SpaceTimeModel,r<‖restActualGraphProjection z‖ →
      let x := restActualGraphProjection z
      let ψ := restActualGraphTimeShear K.late.v
      DifferentiableAt ℝ K.late.v x ∧ C.metric (ψ z)=C.metric (restTimeWrittenSlice τ x) ∧
        (K.foliation K.p).W.metric z=actualCoordinatePull ψ C.metric z ∧
        restMassPhysicalSpatialBlock (K.foliation K.p).W.metric z=K.late.h x := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro uC
  let E := K.atlas.chart K.p
  have cut' : ∀ y∈E.target,(D.product (0,E.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) := by
    unfold E
    rw [K.chartEq]
    exact cut
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  let v := K.late.v
  let ψ := restActualGraphTimeShear v
  let G := restActualOriginalAdaptedMetric C v
  let g := restMassActualNativeSpacetimeTensorPull
    (fun x=>(restMassActualProductChartRead D.product E D.a⁻¹ x).val) H.g
  let P := K.foliation K.p
  have app : v=restMassActualOriginalGraphHarmonicHeight H τ D E u := by
    unfold v E
    rw [K.lateHeight,K.chartEq]
  have V : (fun y=>(D.a⁻¹)⁻¹*u (E.symm y))=v := by
    rw [app]
    funext y
    change (D.a⁻¹)⁻¹*u (E.symm y)=D.a*u (E.symm y)
    rw [inv_inv]
  have vC : ContDiffOn ℝ ∞ v E.target := app.symm ▸
    (rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D E u (K.smoothCharts.2 K.p) uC)
  -- Convert the native chart defined on the whole genuine harmonic tube; the metric fields
  -- of its restriction and of the original cofinal domain are definitionally identical.
  have loc := rest_mass_actual_native_product_metric_reads_same_harmonic_fields
    H τ D r hc hp E cut' (K.smoothCharts.2 K.p)
  have Agraph := (rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice
    D.product u E D.a⁻¹ (inv_ne_zero D.a0.ne') uC D.productSmooth (K.smoothCharts.2 K.p) H.g).1
  obtain ⟨pt,met,_,_,_,_⟩ := tag K.p
  have same (z : SpaceTimeModel) (hz : r<‖restActualGraphProjection z‖) : P.W.metric z=G z := by
    have ht := K.endChart (hl.trans_lt hz)
    have h0 := met ht
    have e0 := Agraph ht
    have W : restActualGraphProjection (ψ z)=restActualGraphProjection z :=
      rest_mass_actual_graph_time_shear_keeps_true_spatial_projection v z
    have hz' : ψ z∈normActualRestPhysicalFarCoordinates r := by
      change r<‖normOriginalRestDensitySpatialCL (ψ z)‖
      rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial,W]
      exact hz
    have st' : restActualGraphProjection (ψ z)∈E.target := by
      rw [W]
      exact ht
    have E₀ : g (ψ z)=C.metric (ψ z) := loc ⟨st',hz'⟩
    change actualCoordinatePull (restActualGraphTimeShear (fun y=>(D.a⁻¹)⁻¹*u (E.symm y))) g z=_
      at e0
    rw [V] at e0
    exact h0.trans (e0.symm.trans (congrArg
      (fun X : Matrix Ix4 Ix4 ℝ=>(actualChartJacobian ψ z).transpose*X*actualChartJacobian ψ z) E₀))
  have S₀ (z : SpaceTimeModel) (hz : r<‖restActualGraphProjection z‖) :
      z∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL z‖
    rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
    exact hc.trans_lt hz
  have DV (x : SpaceModel) (hx : K.late.R<‖x‖) : DifferentiableAt ℝ v x :=
    ((vC x (K.endChart hx)).contDiffAt (E.open_target.mem_nhds (K.endChart hx))).differentiableAt (by simp)
  have oneSlice (z : SpaceTimeModel) (hz : r<‖restActualGraphProjection z‖) :
      G z=G (restTimeWrittenSlice τ (restActualGraphProjection z)) :=
    rest_mass_actual_adapted_whole_tube_metric_is_constant_on_spatial_fiber C v z
      (S₀ z hz) (DV _ (hl.trans_lt hz)) τ
  change ∀ z : SpaceTimeModel,r<‖restActualGraphProjection z‖ →
    DifferentiableAt ℝ v (restActualGraphProjection z) ∧
      C.metric (ψ z)=C.metric (restTimeWrittenSlice τ (restActualGraphProjection z)) ∧
      P.W.metric z=actualCoordinatePull ψ C.metric z ∧
      restMassPhysicalSpatialBlock P.W.metric z=K.late.h (restActualGraphProjection z)
  intro z hz
  let x := restActualGraphProjection z
  have dv := DV x (hl.trans_lt hz)
  have pp : restActualGraphProjection (ψ z)=x :=
    rest_mass_actual_graph_time_shear_keeps_true_spatial_projection v z
  have t : restTimeWrittenSlice ((ψ z) 0) x=ψ z := by
    rw [← pp,rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
      rest_mass_actual_written_time_and_space_reconstitute_same_point]
  have rib (s : ℝ) (_ : s∈uIcc τ ((ψ z) 0)) :
      restTimeWrittenSlice s x∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice s x)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact hc.trans_lt hz
  have mc := rest_actual_graph_original_metric_constant_along_true_time_fiber C x τ ((ψ z) 0) rib
  rw [t] at mc
  have sx : r<‖restActualGraphProjection (restTimeWrittenSlice 0 x)‖ := by
    rwa [rest_actual_graph_projection_slice]
  have sm := oneSlice (restTimeWrittenSlice 0 x) sx
  rw [rest_actual_graph_projection_slice] at sm
  have metric : P.W.metric z=P.W.metric (restTimeWrittenSlice 0 x) :=
    (same z hz).trans ((oneSlice z hz).trans (sm.symm.trans (same _ sx).symm))
  have A := P.hReads (K.endChart (hl.trans_lt hz))
  rw [pt] at A
  change K.atlas.metric K.p x=restMassPhysicalSpatialBlock P.W.metric (restTimeWrittenSlice 0 x) at A
  have B := K.sameMetric (hl.trans_lt hz : x∈restActualExteriorOpen K.late.R)
  refine ⟨dv,mc,same z hz,?_⟩
  exact (congrArg (fun X : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>X i.succ j.succ)) metric).trans
    (A.symm.trans B)

#print axioms RestMassActualOneGraphNativeADMBook.same_outer_adapted_harmonic_fields
end
end EMClassification.Tod3.RestHarmonic
