import C30RTod5TheSameTrueFiniteGraphPaysItsRegularGradientAndPhysicalPressureAtTheActualPointOfItsScaledCentralAngleR2
import C30RTod5TheLiteralOriginalFiniteMetricInBothPhysicalWritersAgreesInAllScaledAndRegularTangentLegsR4
import C30RTod5TheSameGenuinePositiveMeridianRegraphExactlyMatchesItsScaledRoofThroughoutTheActualSpatialChangeOfChartR2
import C30RTod5TheUnchangedPositivePartOfTheTrueSignedFiniteExtensionIsTheSameOriginalMetricInItsRegularPhysicalWriter
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- Before reflecting, the actual positive meridian of the same old
section has its full derivative bound and pressure in the actual
regular metric. The graph germ, spatial tangent comparison,
normalization of the observer, and equality of ambient metrics all
come from its single original material writer. -/
theorem c30rTod5_the_same_old_positive_finite_meridian_converts_its_scaled_angle_into_the_actual_regular_odd_reflection_input
    (X:E→M)(Gsigned:Cov2)(h:V→ℝ)(w₀ ρ t:ℝ×Ω→ℝ)
    (x:V)(μ ν κ ε L m M₀ A b d:ℝ)(y:Ω)(U:Set Ω)
    (kp:0<κ)(ep:0<ε)(mp:0<m)(Ap:0≤A)(bp:0<b)
    (cx:x 0=1)(cy:x 1=0)(cz:x 2=0)(hL:|h x|≤L)
    (hs:DifferentiableAt ℝ h x):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let B:=actualCoordinatePull C Gsigned
    let js:=actualGraphTiltedRepackImmersion h
    let w:=fun a:V=>w₀ (a 0,(a 1,a 2))
    let jr:=actualGraphTiltedRepackImmersion w
    let z:=js x
    let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
    let q:=(actualAxisRepack (F z)).2
    let p:=F z
    let r:=fun a:V=>ε*a 0
    let θ:=fun a:V=>(y.1+ε*a 1,y.2+ε*a 2)
    let c:=(2*Real.exp (κ*L)/κ)/Real.sqrt m
    let D:=Real.sqrt (A+c^2)
    (∀ᶠ a in 𝓝 x,
      (r a,θ a)∈Ioo (0:ℝ) d×ˢU ∧
      (r a*Real.cosh (κ*h a),θ a)∈Ioo (0:ℝ) (d/2)×ˢU ∧
      t (r a,θ a)=κ*h a) →
    (∀q∈Ioo (0:ℝ) (d/2)×ˢU,
      w₀ q=ρ q*Real.sinh (t (ρ q,q.2)) ∧
      ∀a∈Ioo (0:ℝ) d,a*Real.cosh (t (a,q.2))=q.1→a=ρ q) →
    DifferentiableAt ℝ w q →
    ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C p) →
    Gsigned (C p)=restMassActualNativeSpacetimeTensorPull X H.g (C p) →
    IsUnit (G z).det→IsUnit (B p).det→(G z).transpose=G z→(B p).transpose=B p→
    (∃J:E≃L[ℝ]E,∀a a',chartB G z a a'=graphMinkowskiPair (J a) (J a')) →
    m≤graphActualClockSquare G (axisRead 0) z→
    0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z →
    chartB G z (eAxis 0) (eAxis 0)<0→
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤M₀→
    b^2≤ -B p 0 0→(∀i:Ix4,|B p i i|≤A)→
    (∀i:Ix3,|(actualGraphFullJetDisplay w q).2.2 i|≤ M₀*(D+c)/b) ∧
    ‖(actualGraphFullJetDisplay w q).2.2‖≤3*(M₀*(D+c)/b) ∧
    (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) p:=by
  intro F C G B js w jr z n q p r θ c D close inverse ws phys raw gD bD gSym bSym fr gp gpos tt angle vv bb
  obtain ⟨nn,fut,ort⟩:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
    G h x hs gSym gD gpos
  have same:=c30rTod5_the_same_registered_finite_meridian_and_scaled_roof_agree_throughout_the_actual_regular_regraph_germ
    h w₀ ρ t ε κ d y U x close inverse
  have pos:F z=jr q:=same.self_of_nhds
  have braw:B p=restMassActualNativeSpacetimeTensorPull (X ∘ C) H.g p:=
    (c30rTod5_the_true_regular_rechart_of_the_signed_extension_keeps_the_literal_original_exterior_metric
      X Gsigned μ ν {p} (fun q hq=>by rwa [show q=p from hq]) (fun q hq=>by rwa [show q=p from hq]))
      (mem_singleton p)
  have pair:=c30rTod5_the_same_literal_original_finite_metric_in_its_regular_and_scaled_physical_writers_pays_every_tangent_pair
    X B μ ν κ ε kp ep y z phys braw
  have bD':IsUnit (B (jr q)).det:=by rw [←pos];exact bD
  have bS':(B (jr q)).transpose=B (jr q):=by rw [←pos];exact bSym
  have tt':b^2≤ -B (jr q) 0 0:=by rw [←pos];exact vv
  have bounds(i:Ix4):|B (jr q) i i|≤A:=by rw [←pos];exact bb i
  obtain ⟨legs,norm,press⟩:=
    c30rTod5_the_actual_old_finite_central_angle_of_the_same_true_roof_pays_every_regular_first_column_and_positive_pressure
      G B h w x q n κ ε L m M₀ A b y kp ep mp Ap bp cx cy cz hL hs ws pos same pair
      gD bD' gSym bS' fr gp nn tt fut angle ort tt' bounds
  refine ⟨legs,norm,?_⟩
  change (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) (F z)
  rw [pos]
  exact press

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_positive_finite_meridian_converts_its_scaled_angle_into_the_actual_regular_odd_reflection_input
