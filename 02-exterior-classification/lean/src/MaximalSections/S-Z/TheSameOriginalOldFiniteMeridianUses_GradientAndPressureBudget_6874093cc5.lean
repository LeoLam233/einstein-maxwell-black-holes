import C30RTod5TheActualUncutOldSectionUsesTheSameFamilyPhysicalCenterReaderAtTheLiteralOriginalParameter

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- One signed regular old positive meridian. For every actual
regular point the center is the normalized graph over its *own*
original material radius and angle. Its measured frame and
positive comparison angle give a single pressure and gradient
bound in the very same regular physical metric on the whole
selected positive region. -/
theorem c30rTod5_the_same_positive_old_regular_meridian_keeps_one_pressure_and_first_derivative_budget_after_centering_at_each_actual_original_radius
    (Qe:ActualNormalizedErnstPotentials H)
    (X:E→M)(K:Cov2)(t ρ w:P→ℝ)(O:Set Ω)(Oo:IsOpen O)
    (D:Set V)(δ κ μ ν B m M₀ A b kv:ℝ)(kp:0<κ)(mp:0<m)(Mp:1≤M₀)(A0:0≤A)(bp:0<b):
    let R:=c30rTod6TrueRegularSpatialFoot
    let U:=Ioo (0:ℝ) δ×ˢO
    let U₀:=Ioo (0:ℝ) (δ/2)×ˢO
    let v:=w∘R
    let jr:=actualGraphTiltedRepackImmersion v
    let p₀:=actualGraphVerticalPhysicalSlope v
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let B₀:=actualCoordinatePull C K
    let G₀:=fun ε y=>c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let roof:=fun ε (y:Ω) (a:V)=>t (ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))/κ
    let p:=fun ε y=>actualGraphVerticalPhysicalSlope (roof ε y)
    let j:=fun ε y=>actualGraphTiltedRepackImmersion (roof ε y)
    let z:=fun ε y=>j ε y (endUnitAxis 0)
    ContDiffOn ℝ ∞ t U→ContDiffOn ℝ ∞ w U₀→
    (∀p∈U₀,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
      |w p|≤kv*p.1 ∧ (∀a∈Ioo (0:ℝ) δ,a*Real.cosh (t (a,p.2))=p.1→a=ρ p))→
    (∀x∈D,R x∈U₀)→
    (∀x∈D,let y:Ω:=(x 1,x 2);let ε:=ρ (R x);
      |t (ε,y)/κ|≤B ∧
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C (jr x)) ∧
      K (C (jr x))=restMassActualNativeSpacetimeTensorPull X H.g (C (jr x)) ∧
      IsUnit (B₀ (jr x)).det ∧ (B₀ (jr x)).transpose=B₀ (jr x) ∧
      b^2≤ -B₀ (jr x) 0 0 ∧ ∀i:Ix4,|B₀ (jr x) i i|≤A)→
    (∀x∈D,let y:Ω:=(x 1,x 2);let ε:=ρ (R x);
      IsUnit (G₀ ε y (z ε y)).det ∧ (G₀ ε y (z ε y)).transpose=G₀ ε y (z ε y) ∧
      (∃T:E≃L[ℝ]E,∀a b,chartB (G₀ ε y) (z ε y) a b=graphMinkowskiPair (T a) (T b)) ∧
      0<stationaryGraphPressure (G₀ ε y) (p ε y) (z ε y) ∧
      m≤graphActualClockSquare (G₀ ε y) (axisRead 0) (z ε y) ∧
      chartB (G₀ ε y) (z ε y) (eAxis 0) (eAxis 0)<0 ∧
      -chartB (G₀ ε y) (z ε y) (stationaryGraphNormalCoord (G₀ ε y) (p ε y) (z ε y))
        (graphActualTemporalObserver (G₀ ε y) (axisRead 0) (z ε y))≤M₀)→
    ∃L:NNReal,∃m₀>0,∀x∈D,‖fderiv ℝ v x‖≤(L:ℝ) ∧
      m₀≤stationaryGraphPressure B₀ p₀ (jr x) ∧ |v x|≤kv*x 0:=by
  intro R U U₀ v jr p₀ C B₀ G₀ roof p j z ts ws inv enter regular measured
  let c:ℝ:=(2*Real.exp (κ*B)/κ)/Real.sqrt m
  have cp:0<c:=by dsimp only [c];positivity
  let D₁:=Real.sqrt (A+c^2)
  let ell:=3*(M₀*(D₁+c)/b)
  have Mpos:0<M₀:=zero_lt_one.trans_le Mp
  have ell0:0≤ell:=by dsimp only [ell,D₁];positivity
  let m₀:=(2*M₀*c)⁻¹^2
  have m₀p:0<m₀:=by dsimp only [m₀];positivity
  refine ⟨⟨ell,ell0⟩,m₀,m₀p,?_⟩
  intro x hx
  obtain ⟨height,mod,kRead,NDet,NSym,neg,diag⟩:=regular x hx
  obtain ⟨Dg,Sg,Wg,pr,clock,vert,ang⟩:=measured x hx
  have proof:∀p∈U₀,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
    (∀a∈Ioo (0:ℝ) δ,a*Real.cosh (t (a,p.2))=p.1→a=ρ p):=by
    intro p h
    have w:=inv p h
    exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.2⟩
  obtain ⟨_,_,slope,price⟩:=
    c30rTod5_the_same_true_original_finite_old_section_reads_its_actual_regular_gradient_and_pressure_by_the_executed_family_center_comparison
      Qe (c30rSharpIdentityAtOriginalParameter Qe) X K t ρ w O Oo δ κ μ ν B m M₀ A b kp mp A0 bp x
      (enter x hx) ts ws proof height mod kRead Dg NDet Sg NSym Wg pr clock ang vert neg diag
  exact ⟨slope,price,(inv (R x) (enter x hx)).2.2.2.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_old_regular_meridian_keeps_one_pressure_and_first_derivative_budget_after_centering_at_each_actual_original_radius
