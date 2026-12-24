import integration_tod3.RestActualOriginalHorizonNoBoundary
import integration_tod3.RestActualAmbientProperSpeedEnvelope

/-! The exact no-inner contradiction on the original spacetime.
A proper original stationary product with unit lapse and parallel
normal cannot have the original nonempty DOC horizon when its one
real Euclidean tail has the usual nondegenerate h and bounded
shift. Ambient normal boxes are produced from original g. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_original_horizon_forbids_no_inner_parallel_graph
    (H : ClassificationInput (M:=M) (S:=S)) (clock radial : M→ℝ) (R m L : ℝ) (m0 : 0<m)
    (proper : ∀ a c d : ℝ,IsCompact (H.outside∩{y | |clock y-a|≤c ∧ radial y≤d}))
    (radC : ContinuousOn radial H.outside)
    (localClock : ∀ p z,z∈((extChartAt STModel p).target ∩
      (extChartAt STModel p).symm ⁻¹' H.outside)→
      ∃ A : RestActualAdaptedParallelUnitLapseChart (coordTensor H.g p)
        (clock ∘ (extChartAt STModel p).symm),z∈A.U)
    (localTail : ∀ p z,z∈((extChartAt STModel p).target ∩
      (extChartAt STModel p).symm ⁻¹' H.outside)→R<radial ((extChartAt STModel p).symm z)→
      ∃ A : RestActualAdaptedParallelUnitLapseChart (coordTensor H.g p)
        (clock ∘ (extChartAt STModel p).symm),
        z∈A.U ∧ restActualGraphProjection (A.f z)≠0 ∧
        EqOn (radial ∘ (extChartAt STModel p).symm)
          (fun y=>‖restActualGraphProjection (A.f y)‖) A.U ∧
        (∀ v : SpaceModel,m*‖v‖^2≤endMatrixPair (restMassPhysicalSpatialBlock A.W.metric (A.f z)) v v) ∧
        ‖restActualGraphProjection (eAxis 0-A.W.normal (A.f z))‖≤L) :
    False := by
  apply rest_mass_actual_original_horizon_excludes_proper_speed_envelope H clock radial R proper
  intro p c arc b b0
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let τ := clock ∘ e.symm
  let ρ := radial ∘ e.symm
  let E := e.target ∩ e.symm ⁻¹' H.outside
  have C : ContinuousOn ρ E :=
    radC.comp ((continuousOn_extChartAt_symm p).mono inter_subset_left) (fun _ hz=>hz.2)
  have gReg : RegularWrittenMetric G e.target := fun z hz=>
    ⟨actualMetricJetAt H.g H.g_smooth p z hz,
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne,
      (actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hz).symm⟩
  obtain ⟨B,D,B0,D0,reading⟩ := rest_mass_actual_same_ambient_geodesic_proper_tail_speeds
    G e.target E gReg τ ρ C R m L m0 c arc (localClock p) (localTail p)
  refine ⟨B,D,B0,D0,?_⟩
  intro t ht h
  have K : MapsTo (fun s=>(c s).1) (Icc 0 t) E :=
    fun s hs=>⟨(arc s ⟨hs.1,hs.2.trans ht.2⟩).1,h hs⟩
  exact reading t ht K

#print axioms rest_mass_actual_original_horizon_forbids_no_inner_parallel_graph
end
end EMClassification.Tod3.RestHarmonic
