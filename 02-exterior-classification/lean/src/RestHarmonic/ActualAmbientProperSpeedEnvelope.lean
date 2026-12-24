import integration_tod3.RestActualAmbientParallelClock
import integration_tod3.RestActualParallelGraphSpatialSpeed
import integration_tod3.RestActualSpatialRadiusDerivative
import integration_tod3.RestActualSpatialKomarAtlas

/-! The no-inner unit-lapse original geometry supplies the proper
speed envelope for every ambient affine arc. All local clocks and
metric energies are evaluated on the same ambient tangent. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

structure RestActualAdaptedParallelUnitLapseChart (G : Cov2) (τ : SpaceTimeModel→ℝ) where
  U : Set SpaceTimeModel
  O : Set SpaceTimeModel
  W : RestActualOriginalMaximalFoliation O
  f : SpaceTimeModel→SpaceTimeModel
  openU : IsOpen U
  baseReads : EqOn G (actualCoordinatePull f W.metric) U
  image : MapsTo f U O
  smooth : ∀ z∈U,ContDiffAt ℝ 2 f z
  unit : ∀ z∈U,IsUnit (actualChartJacobian f z).det
  clock : EqOn τ (fun z=>f z 0) U
  lapseOne : ∀ z∈O,W.lapse z=1
  normalParallel : ∀ z∈O,chartCovariantVectorSlot W.metric W.normal z=0

theorem RestActualAdaptedParallelUnitLapseChart.same_clock_covector
    {G : Cov2} {τ : SpaceTimeModel→ℝ} (A : RestActualAdaptedParallelUnitLapseChart G τ)
    {z : SpaceTimeModel} (hz : z∈A.U) (v : SpaceTimeModel) :
    fderiv ℝ τ z v=fderiv ℝ A.f z v 0 := by
  have k := (axisRead (0:Ix4)).hasFDerivAt.comp z ((A.smooth z hz).differentiableAt (by decide)).hasFDerivAt
  have E : ∀ᶠ y in 𝓝 z,y∈A.U := A.openU.mem_nhds hz
  have l := (k.congr_of_eventuallyEq (show τ=ᶠ[𝓝 z] (fun z=>A.f z 0) from
    E.mono (fun _ hy=>A.clock hy))).fderiv
  rw [l]
  rfl

theorem rest_mass_actual_same_ambient_geodesic_proper_tail_speeds
    (G : Cov2) (V E : Set SpaceTimeModel) (gReg : RegularWrittenMetric G V)
    (τ ρ : SpaceTimeModel→ℝ) (ρC : ContinuousOn ρ E) (R m L : ℝ)
    (m0 : 0<m) (c : ℝ→GeodesicState) (arc : TrueGeodesicArc G V c (Icc 0 1))
    (localClock : ∀ z∈E,∃ A : RestActualAdaptedParallelUnitLapseChart G τ,z∈A.U)
    (localTail : ∀ z∈E,R<ρ z→
      ∃ A : RestActualAdaptedParallelUnitLapseChart G τ,z∈A.U ∧
        restActualGraphProjection (A.f z)≠0 ∧
        EqOn ρ (fun y=>‖restActualGraphProjection (A.f y)‖) A.U ∧
        (∀ v : SpaceModel,m*‖v‖^2≤endMatrixPair (restMassPhysicalSpatialBlock A.W.metric (A.f z)) v v) ∧
        ‖restActualGraphProjection (eAxis 0-A.W.normal (A.f z))‖≤L) :
    ∃ C D : ℝ,0≤C ∧ 0≤D ∧
      ∀ t∈Icc (0:ℝ) 1,MapsTo (fun s=>(c s).1) (Icc 0 t) E→
        (∀ s∈Icc 0 t,∃ d,HasDerivAt (τ ∘ fun r=>(c r).1) d s ∧ |d|≤C) ∧
        ContinuousOn (ρ ∘ fun r=>(c r).1) (Icc 0 t) ∧
        ∀ s∈Ioo 0 t,R<ρ (c s).1→∃ d,HasDerivAt (ρ ∘ fun r=>(c r).1) d s ∧ |d|≤D := by
  let C := |restMassActualClockVelocity τ c 0|
  let v0 := restMassActualClockVelocity τ c 0
  let E0 := chartB G (c 0).1 (c 0).2 (c 0).2
  let D := 1+(E0+v0^2)/m+C*L
  refine ⟨C,max 0 D,abs_nonneg _,le_max_left _ _,?_⟩
  intro t ht stays
  have a : TrueGeodesicArc G V c (Icc 0 t) := fun s hs=>arc s ⟨hs.1,hs.2.trans ht.2⟩
  have clk (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt (τ ∘ fun r=>(c r).1) (restMassActualClockVelocity τ c s) s ∧
      HasDerivAt (restMassActualClockVelocity τ c) 0 s := by
    obtain ⟨A,hA⟩ := localClock _ (stays hs)
    exact rest_mass_actual_ambient_clock_velocity_derivative_at_adapted_germ G V (Icc 0 t) c a τ
      A.U A.O A.W A.f A.openU A.baseReads A.image A.smooth A.unit A.clock A.lapseOne A.normalParallel s hs hA
  have R' := rest_mass_actual_geodesic_clock_and_energy_price_from_jets τ G V c t a gReg clk
  have cp : ContinuousOn (fun s=>(c s).1) (Icc 0 t) :=
    fun s hs=>(a.position_jet hs).continuousAt.continuousWithinAt
  refine ⟨(fun s hs=>⟨v0,(R' s hs).1,le_rfl⟩),ρC.comp cp stays,?_⟩
  intro s hs far
  have hst := Ioo_subset_Icc_self hs
  let z := (c s).1
  let v := (c s).2
  obtain ⟨A,Az,nz,read,hmet,hshift⟩ := localTail z (stays hst) far
  let w := fderiv ℝ A.f z v
  have rD := ((A.smooth z Az).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq s
    (a.position_jet hst) rfl
  have wD : HasDerivAt (fun t=>restActualGraphProjection (A.f (c t).1))
      (restActualGraphProjection w) s :=
    restActualGraphProjection.hasFDerivAt.comp_hasDerivAt_of_eq s rD rfl
  have E : chartB A.W.metric (A.f z) w w=E0 := by
    rw [←rest_mass_actual_two_pull_any_ambient_tangents A.f A.W.metric z v v
      ((A.smooth z Az).differentiableAt (by decide))]
    have eq := A.baseReads Az
    have T : chartB (actualCoordinatePull A.f A.W.metric) z v v=chartB G z v v := by
      simp only [chartB_eval,←eq]
    exact T.trans (R' s hst).2
  have X : w 0=v0 := by
    have eq := (R' s hst).1.unique (clk s hst).1
    have J : restMassActualClockVelocity τ c s=w 0 :=
      A.same_clock_covector Az v
    exact J.symm.trans eq.symm
  have ws := rest_mass_actual_parallel_unit_lapse_spatial_speed A.W (A.f z) w (A.image Az)
    (A.lapseOne _ (A.image Az)) m L m0 hmet hshift
  rw [E,X] at ws
  obtain ⟨d,dD,db⟩ := rest_mass_actual_spatial_radius_deriv_at_nonzero _ s _ wD nz
  have same : (ρ ∘ fun r=>(c r).1)=ᶠ[𝓝 s]
      (fun t=>‖restActualGraphProjection (A.f (c t).1)‖) :=
    ((a.position_jet hst).continuousAt.eventually (A.openU.mem_nhds Az)).mono (fun _ ht=>read ht)
  exact ⟨d,dD.congr_of_eventuallyEq same,db.trans (ws.trans (le_max_right _ _))⟩

#print axioms RestActualAdaptedParallelUnitLapseChart.same_clock_covector
#print axioms rest_mass_actual_same_ambient_geodesic_proper_tail_speeds
end
end EMClassification.Tod3.RestHarmonic
