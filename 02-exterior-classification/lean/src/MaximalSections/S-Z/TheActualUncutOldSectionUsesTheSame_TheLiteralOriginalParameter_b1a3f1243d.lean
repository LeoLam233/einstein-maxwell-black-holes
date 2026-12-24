import C30RTod6EveryTruePositiveRegularPointOfThePuncturedLimitSelectsItsOwnPhysicalRindlerCenterAndReadsItsGradientAndPressureFromTheSequenceAtThatExactRadius

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

/-- Consume the real moving-center comparison at the literal
original parameter and on the same actual old graph. A constant
jet sequence here is only the existing old physical central
reader, not an independent uncut solution or a new angle bound. -/
theorem c30rTod5_the_same_true_original_finite_old_section_reads_its_actual_regular_gradient_and_pressure_by_the_executed_family_center_comparison
    (Qe:ActualNormalizedErnstPotentials H)(rawOne:c30rGlobalSharpTensor Qe 1=H.g)
    (X:E→M)(K:Cov2)(t ρ w:P→ℝ)(O:Set Ω)(Oo:IsOpen O)
    (δ κ μ ν L m M₀ A b:ℝ)(kp:0<κ)(mp:0<m)(Ap:0≤A)(bp:0<b)(x:V):
    let Q:=c30rTod6TrueRegularSpatialFoot
    let U:Set P:=Ioo (0:ℝ) δ×ˢO
    let Up:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
    let ε:=ρ (Q x)
    let y:Ω:=(x 1,x 2)
    let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
    let h:=fun a:V=>t (J a)/κ
    let c₀:=endUnitAxis 0
    let j:=actualGraphTiltedRepackImmersion h
    let v:=w∘Q
    let jr:=actualGraphTiltedRepackImmersion v
    let z:=j c₀
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let B:=actualCoordinatePull C K
    let p:=actualGraphVerticalPhysicalSlope h
    let c:=(2*Real.exp (κ*L)/κ)/Real.sqrt m
    let D:=Real.sqrt (A+c^2)
    Q x∈Up→ContDiffOn ℝ ∞ t U→ContDiffOn ℝ ∞ w Up→
    (∀p∈Up,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
      ∀a∈Ioo (0:ℝ) δ, a*Real.cosh (t (a,p.2)) = p.1 → (a = ρ p))→
    |t (ε,y)/κ|≤L→ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C (jr x))→
    K (C (jr x))=restMassActualNativeSpacetimeTensorPull X H.g (C (jr x))→
    IsUnit (G z).det→IsUnit (B (jr x)).det→(G z).transpose=G z→(B (jr x)).transpose=B (jr x)→
    (∃T:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (T a) (T b))→
    0<stationaryGraphPressure G p z→m≤graphActualClockSquare G (axisRead 0) z→
    -chartB G z (stationaryGraphNormalCoord G p z) (graphActualTemporalObserver G (axisRead 0) z)≤M₀→
    chartB G z (eAxis 0) (eAxis 0)<0→b^2≤ -B (jr x) 0 0→(∀i:Ix4,|B (jr x) i i|≤A)→
    0<ε ∧ F z=jr x ∧ ‖fderiv ℝ v x‖≤3*(M₀*(D+c)/b) ∧
    (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (jr x):=by
  intro Q U Up ε y J h c₀ j v jr z F C G B p c D xp ts ws inv height xreg raw gd bd gy bym gl pr cov angle time side bound
  have Xg:c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y=G:=by rw [rawOne]
  have Kread:K (C (jr x))=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1) (C (jr x)):=by
    rw [rawOne];exact raw
  let m₀:=stationaryGraphPressure G p z
  have m₀p:0<m₀:=pr
  apply c30rTod6_every_point_on_the_true_positive_regular_half_of_the_parameter_limit_is_its_own_physical_center_and_receives_the_full_uniform_gradient_and_pressure_price_there
    Qe 1 X K t ρ w O Oo δ κ μ ν L m M₀ A b m₀ kp mp Ap bp m₀p
    (fun _=>G) (fun _=>p) (fun _=>z) x xp ts ws inv height xreg Kread
  · rw [Xg]
    exact gd
  · exact bd
  · rw [Xg]
    exact gy
  · exact bym
  · rw [Xg]
    exact gl
  · intro i k
    rw [Xg]
    exact tendsto_const_nhds
  · intro i
    exact tendsto_const_nhds
  · exact Eventually.of_forall (fun _=>⟨le_rfl,cov,angle⟩)
  · rw [Xg]
    exact time
  · exact side
  · exact bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_original_finite_old_section_reads_its_actual_regular_gradient_and_pressure_by_the_executed_family_center_comparison
