import C30RTod5TheSamePhysicalMeanCurvatureOrdersTheActualStationaryComparisonFluxInItsOriginalRoomR3

namespace EMClassification.Tod4
open Set Function Filter Matrix TopologicalSpace
open Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "Slope" => SpaceModel→L[ℝ]ℝ

/-- Derivatives of one original height in the same chart and same
spacetime metric as the geometric mean curvature. The symbol is
evaluated at its own true height gradient. -/
structure C30RTod5PhysicalBarrierHeightJets (G : Cov2) (read : SpaceModel→SpaceTimeModel)
    (q : SpaceModel) (h : SpaceModel→ℝ) where
  actual : C30RTod5NativeStationaryComparisonHeight G read q h
  near : ∀ᶠ y in 𝓝 q,DifferentiableAt ℝ h y
  H : SpaceModel→L[ℝ]Slope
  second : HasFDerivAt (fderiv ℝ h) H q
  K : SpaceModel×Slope→L[ℝ]SpaceModel
  flux : HasFDerivAt (c30rTod5StationaryFluxOfReadSlope G read) K (q,fderiv ℝ h q)
  symbol : ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic
    (c30rTod5ActualPositiveStationarySymbol G (read q) (fderiv ℝ h q)) w

variable {X : Type*} [TopologicalSpace X]

/-- All three heights use one physical receiving chart: solution,
opposite actual barriers, signed seam included. This is a local
certificate of genuine geometric equations, rather than a supplied
coordinate comparison inequality. -/
structure C30RTod5OnePhysicalTwoBarrierRoom (u bLower bUpper : X→ℝ) (x : X) where
  chart : OpenPartialHomeomorph X SpaceModel
  mem : x∈chart.source
  G : Cov2
  read : SpaceModel→SpaceTimeModel
  base : C30RTod5NativeStationaryComparisonRead G read (chart x)
  inverseSym : ((G (read (chart x)))⁻¹).transpose=(G (read (chart x)))⁻¹
  actual : C30RTod5PhysicalBarrierHeightJets G read (chart x) (u∘chart.symm)
  lower : C30RTod5PhysicalBarrierHeightJets G read (chart x) (bLower∘chart.symm)
  upper : C30RTod5PhysicalBarrierHeightJets G read (chart x) (bUpper∘chart.symm)
  zero : chartVectorDivergence G (stationaryGraphNormalCoord G actual.actual.p) (read (chart x))=0
  plus : 0<chartVectorDivergence G (stationaryGraphNormalCoord G lower.actual.p) (read (chart x))
  minus : chartVectorDivergence G (stationaryGraphNormalCoord G upper.actual.p) (read (chart x))<0

private theorem C30RTod5OnePhysicalTwoBarrierRoom.the_original_two_local_contacts
    {u bLower bUpper : X→ℝ} {x : X} (R : C30RTod5OnePhysicalTwoBarrierRoom u bLower bUpper x) :
    Nonempty (C30RTod5ActualStrictStationaryBarrierRoom u bUpper x) ∧
    Nonempty (C30RTod5ActualStrictStationaryBarrierRoom bLower u x) := by
  let q := R.chart x
  obtain ⟨up,low⟩ :=
    c30rTod5_the_two_true_physical_barrier_curvatures_order_the_original_three_stationary_contact_currents
      R.G R.read q (u∘R.chart.symm) (bLower∘R.chart.symm) (bUpper∘R.chart.symm)
      R.base R.actual.actual R.lower.actual R.upper.actual R.zero R.plus R.minus
  have pressure (h : SpaceModel→ℝ) (A : C30RTod5PhysicalBarrierHeightJets R.G R.read q h) :
      0<stationaryGraphPressure R.G (fun _ j=>fderiv ℝ h q (endUnitAxis j)) (R.read q) := by
    have eq (j : Ix3) : A.actual.p (R.read q) j=fderiv ℝ h q (endUnitAxis j) :=
      A.actual.slope.self_of_nhds j
    have originalPressure := A.actual.pressure
    unfold stationaryGraphPressure at originalPressure ⊢
    simpa only [eq] using originalPressure
  let build {a b : X→ℝ}
      (A : C30RTod5PhysicalBarrierHeightJets R.G R.read q (a∘R.chart.symm))
      (B : C30RTod5PhysicalBarrierHeightJets R.G R.read q (b∘R.chart.symm))
      (strict : c30rTod5StationaryGraphDivergenceInItsOwnRead R.G R.read (b∘R.chart.symm) q <
                c30rTod5StationaryGraphDivergenceInItsOwnRead R.G R.read (a∘R.chart.symm) q) :
      C30RTod5ActualStrictStationaryBarrierRoom a b x :=
    { chart := R.chart, origin := R.mem, G := R.G, read := R.read
      uD := A.near, bD := B.near, Hu := A.H, Hb := B.H, u₂ := A.second, b₂ := B.second
      K := A.K, fluxD := A.flux, neg := R.base.det, sym := R.inverseSym
      pressure := pressure _ A, symbol := A.symbol, strict := strict }
  exact ⟨⟨build R.actual R.upper up⟩,⟨build R.lower R.actual low⟩⟩

/-- A compact filled physical end is controlled on both sides by
the genuine upper and lower curvatures. Only its true retained rim
heights enter. The round seam is an interior point, not another
boundary at which one is allowed to assume the wanted estimate. -/
theorem c30rTod5_the_entire_same_filled_end_height_is_between_its_true_physical_barriers_without_a_seam_boundary
    (K : Set X) (KC : IsCompact K) (u bLower bUpper : X→ℝ)
    (UC : ContinuousOn u K) (LC : ContinuousOn bLower K) (BC : ContinuousOn bUpper K)
    (rim : ∀ x∈K,x∈frontier K→bLower x≤u x ∧ u x≤bUpper x)
    (rooms : ∀ x∈interior K,Nonempty (C30RTod5OnePhysicalTwoBarrierRoom u bLower bUpper x)) :
    ∀ x∈K,bLower x≤u x ∧ u x≤bUpper x := by
  have read (x : X) (X₀ : x∈interior K) :
      Nonempty (C30RTod5ActualStrictStationaryBarrierRoom u bUpper x) ∧
      Nonempty (C30RTod5ActualStrictStationaryBarrierRoom bLower u x) := by
    obtain ⟨R⟩ := rooms x X₀
    exact R.the_original_two_local_contacts
  have b :=
    c30rTod5_the_true_strict_stationary_graph_barrier_controls_the_whole_compact_end_from_only_its_actual_reference_rims
      K KC u bUpper UC BC (fun x X₀ F=>(rim x X₀ F).2) (fun x X₀=>(read x X₀).1)
  have a :=
    c30rTod5_the_true_strict_stationary_graph_barrier_controls_the_whole_compact_end_from_only_its_actual_reference_rims
      K KC bLower u LC UC (fun x X₀ F=>(rim x X₀ F).1) (fun x X₀=>(read x X₀).2)
  exact fun x X₀=>⟨a x X₀,b x X₀⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_entire_same_filled_end_height_is_between_its_true_physical_barriers_without_a_seam_boundary