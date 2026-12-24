import C30RSeatSpin.OriginalPhysicalTheSameActualLogarithmicRosterProducesItsWholeMeasuredDiracExhaustionAndAllTheLabelledOriginalEndPricesR4

/-! Actual Dirac rates are local on a genuine open end. In particular
the Gaussian and the original log readers can disagree off their
common end, but have the same native gradient and current there. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd SpinObstruction
  SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Q:Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Nonempty Q] [SecondCountableTopology Q]

def C30RTod2ActualFiveDiracSlabPrices (C:ActualSpatialMetricAtlas Q)
    (F:ActualC30RMarkedSpinLift C)(E Z:RestActualSpatialDivergenceField C)(U:Set Q)(d:Q→ℝ):Prop:=
  ∃T V Grad Emax Zmax Smax:ℝ,0≤V ∧
    (∀s≥T,C.volume {q|q∈U ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
    ∀q∈U,T≤d q→
      let p:=F.nativeScalarGradient q (d∘(C.chart q).symm) (C.chart q q)
      SpinClifford.dot p p≤Grad ∧ |E.pairing d q|≤Emax ∧ |Z.pairing d q|≤Zmax ∧
        |actualNativeFullScalarCurvature (C.metric q) (C.chart q q)|≤Smax

theorem c30rTod2_the_same_true_five_dirac_prices_restrict_to_any_smaller_open_logarithmic_room
    (C:ActualSpatialMetricAtlas Q)(F:ActualC30RMarkedSpinLift C)(E Z:RestActualSpatialDivergenceField C)
    (U V:Set Q)(Uo:IsOpen U)(sub:U⊆V)(d e:Q→ℝ)(same:EqOn d e U)
    (price:C30RTod2ActualFiveDiracSlabPrices C F E Z V e):
    C30RTod2ActualFiveDiracSlabPrices C F E Z U d:=by
  obtain ⟨T,V₀,G,E₀,Z₀,B,Vp,slab,point⟩:=price
  refine ⟨T,V₀,G,E₀,Z₀,B,Vp,?_ ,?_⟩
  · intro s sh
    refine (measure_mono (show {q|q∈U ∧ d q∈Icc s (s+1)}⊆{q|q∈V ∧ e q∈Icc s (s+1)} from ?_)).trans (slab s sh)
    intro q hq
    exact ⟨sub hq.1,same hq.1 ▸ hq.2⟩
  · intro q hq h
    let P:=C.chart q
    let y:=P q
    have sy:q∈P.source:=C.memSource q
    have ty:y∈P.target:=P.map_source sy
    have nd:Tendsto P.symm (𝓝 y) (𝓝 q):=by
      have t:ContinuousAt P.symm y:=P.continuousAt_symm ty
      rwa [ContinuousAt,P.left_inv sy] at t
    have germ:d∘P.symm =ᶠ[𝓝 y] e∘P.symm:=
      (nd.eventually (Uo.eventually_mem hq)).mono (fun z hz=>same hz)
    have D:=germ.fderiv_eq (𝕜:=ℝ)
    have g:F.nativeScalarGradient q (d∘P.symm) y=F.nativeScalarGradient q (e∘P.symm) y:=by
      unfold ActualC30RMarkedSpinLift.nativeScalarGradient
      rw [D]
    have cur (X:RestActualSpatialDivergenceField C):X.pairing d q=X.pairing e q:=by
      unfold RestActualSpatialDivergenceField.pairing
      exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (X.vector q y)) D
    change SpinClifford.dot (F.nativeScalarGradient q (d∘P.symm) y) (F.nativeScalarGradient q (d∘P.symm) y)≤G ∧
      |E.pairing d q|≤E₀ ∧ |Z.pairing d q|≤Z₀ ∧ |actualNativeFullScalarCurvature (C.metric q) (P q)|≤B
    rw [g,cur E,cur Z]
    exact point q (sub hq) (same hq ▸ h)

theorem c30rTod2_the_same_native_log_clock_is_smooth_in_the_actual_marked_physical_gauss_chart
    [ChartedSpace SpaceModel Q]
    (C:ActualSpatialMetricAtlas Q)
    (inv:∀p,ContMDiffOn CutModel CutModel ∞ (C.chart p).symm (C.chart p).target)
    (U:Set Q)(Uo:IsOpen U)(d e:Q→ℝ)(same:EqOn d e U)(smooth:ContMDiffOn CutModel RModel ∞ e U):
    letI:ChartedSpace SpaceModel Q:=C.actualSamePhysicalChartedSpace
    ContMDiffOn CutModel RModel ∞ d U:=by
  have hs:ContMDiffOn CutModel RModel ∞ d U:=smooth.congr same
  have writer(p:Q)(hp:p∈U):ContMDiffAt CutModel RModel ∞ (d∘(C.chart p).symm) (C.chart p p):=by
    have x:C.chart p p∈(C.chart p).target:=(C.chart p).map_source (C.memSource p)
    have y:(C.chart p).symm (C.chart p p)∈U:=by rwa [(C.chart p).left_inv (C.memSource p)]
    exact ((hs _ y).contMDiffAt (Uo.mem_nhds y)).comp _ ((inv p).contMDiffAt ((C.chart p).open_target.mem_nhds x))
  letI:ChartedSpace SpaceModel Q:=C.actualSamePhysicalChartedSpace
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_source.mpr
  change ContMDiffWithinAt CutModel RModel ∞ (d∘(C.chart p).symm) (range CutModel) (C.chart p p)
  exact (writer p hp).contMDiffWithinAt

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_true_five_dirac_prices_restrict_to_any_smaller_open_logarithmic_room
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_native_log_clock_is_smooth_in_the_actual_marked_physical_gauss_chart
