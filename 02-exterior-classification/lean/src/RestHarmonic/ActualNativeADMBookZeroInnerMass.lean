import integration_tod3.RestActualNativeADMBookKomar
import integration_tod3.RestActualNoInnerTailGraphCofinal
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! Zero inner ends imply zero ADM mass and unit physical lapse on the same true graph. The cofinal Komar window need not start at the radius of the physical harmonic PDE. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.zero_mass_without_inner_ends
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (noInner : ∀ r>K.late.R,IsCompact
      {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖)}) :
    D.sameADMMass=0 ∧ (∀ x,K.N x=1) ∧ (∀ x,K.Q x=0) := by
  let Y := OrbitSpace H.flow H.outside
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : Nonempty Y := ⟨K.p⟩
  let _ : SecondCountableTopology Y := H.actualOutsideOrbitSecondCountable
  let _ : ChartedSpace SpaceModel Y := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Y := H.actualOrbitIsManifold
  let _ : T2Space Y := H.actualOutsideOrbitT2
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=Y)
  let _ : SigmaCompactSpace Y := inferInstance
  let _ : NormalSpace Y := inferInstance
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  have sur : Function.Surjective H.actualOrbitProjection :=
    fun q=>⟨D.product (0,q),D.orbit 0 q⟩
  have pre : IsPreconnected (Set.univ : Set Y) := by
    have W := (isPreconnected_univ : IsPreconnected (Set.univ : Set H.outside)).image
      H.actualOrbitProjection H.actualOutsideOrbitOpenProjection.continuous.continuousOn
    have WW : H.actualOrbitProjection '' (Set.univ : Set H.outside) = (Set.univ : Set Y) :=
      Set.eq_univ_of_forall fun q=>let ⟨p,hp⟩:=sur q; ⟨p,Set.mem_univ p,hp⟩
    exact WW ▸ W
  let _ : PreconnectedSpace Y := ⟨pre⟩
  have smooth (q x : Y) (hx : x∈(K.atlas.chart q).source∩(K.atlas.chart K.p).source) :
      ContDiffAt ℝ ∞ (K.atlas.transition q K.p) (K.atlas.chart q x) :=
    rest_mass_actual_native_chart_transition_cinfty _ _ x hx (K.smoothCharts.2 q) (K.smoothCharts.1 K.p)
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  let L := restMassActualWholeTubeCriticalData H τ D D.cutRadius le_rfl
  have tail (x : SpaceModel) (hx : D.cutRadius<‖x‖) :
      restTimeWrittenSlice τ x∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  let n : GraphUnitSphere := ⟨endUnitAxis 0,by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_original_end_axis_unit]⟩
  have dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts
    K.atlas K.N K.Q K.foliation dim
  have pos := rest_mass_actual_original_atlas_metric_positive_produced K.atlas K.N K.Q K.foliation
  obtain ⟨B,komar⟩ := K.same_original_closed_Komar cut
  let R := max D.productRadius K.late.R
  exact rest_mass_original_no_inner_harmonic_tail_and_same_graph_separate_radii
    K.atlas B K.p smooth K.smoothCharts.2 L tail D.sameADMMass
    (rest_mass_actual_whole_tube_has_same_ADM H τ D D.cutRadius le_rfl)
    R (fun _ hy=>K.endChart ((le_max_right D.productRadius K.late.R).trans_lt hy))
    (fun r hr=>K.closedTail r ((le_max_right D.productRadius K.late.R).trans_lt hr))
    (fun r hr=>noInner r ((le_max_right D.productRadius K.late.R).trans_lt hr))
    (komar R le_rfl) K.N K.Q J.1
    (rest_mass_actual_original_atlas_lapse_force_continuous K.atlas K.N K.Q K.foliation dim)
    K.Npositive K.Qnonnegative (fun p y hy=>(K.foliation p).actual_induced_metric_symmetric y hy)
    pos (fun p y hy=>(K.foliation p).native_original_Jacobi y hy)
    K.late (fun _ h=>K.sameMetric h) (fun _ h=>K.sameLapse h) n

#print axioms RestMassActualOneGraphNativeADMBook.zero_mass_without_inner_ends
end
end EMClassification.Tod3.RestHarmonic
