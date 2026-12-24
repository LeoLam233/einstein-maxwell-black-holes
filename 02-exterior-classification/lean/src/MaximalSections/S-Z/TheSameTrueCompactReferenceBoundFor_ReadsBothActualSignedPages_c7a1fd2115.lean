import C30RTod5TheActuallySolvedOldMaximalGraphIsEvenAcrossItsOwnPhysicalJoinWithoutAnotherStationaryMetricR2
import C30RTod5TheSameActuallySolvedOldGraphObtainsItsCompactHeightBoundFromOnlyTheOriginalPhysicalCausalWindowR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Ω"=>(ℝ×ℝ)
local notation "S₁"=>({(1:ℝ)}:Set ℝ)

set_option maxHeartbeats 0 in

/-- A bound read on the original retained copy of the solved old
section is the same bound on the entire true signed reference rim.
The negative page is read by the original model reflection. Neither
another old height nor a route through the shrinking cap is chosen. -/
theorem c30rTod5_the_unchanged_original_height_bound_on_a_fixed_real_reference_set_is_the_same_bound_on_both_pages_of_its_actual_solved_double
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (wm:W.model=P.producesIntrinsicCaps.writtenModel)
    (old:Bool×Q)(terminal:J)
    (q:c30rTod5SameOriginalCut e c)
    (calm:let x:=(N.product (0,q.val)).val;H.g x (H.T x) (H.T x)<0):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let d: c30rTod5SameOriginalCut e c→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let x₀:=actualFillingDoubleIncl d true q
    let i₀:C30RTod5SignedFillIndex H J:=.inl (true,q.val)
    (C.chart i₀) x₀=(extChartAt CutModel q.val) q.val →
    (Z.actualTensor 1 i₀ (C.chart i₀ x₀)=c30rGSharpFromOriginal N Qe q.val 1
      (actualAxisRepack.symm (0,(extChartAt CutModel q.val) q.val))) →
    ∀(A':ActualSpatialMetricAtlas D)
      (F:C30RTod5ActualSameFillingSharpFamily A')
      (j:D→C30RTod5SignedFillIndex H J)(u:D→ᵇℝ),
      (∀x,A'.chart x=C.chart (j x))→j x₀=i₀→
      (∀x y,F.G 1 x y=Z.actualTensor 1 (j x) y)→
      C30RTod5ActualNormalizedSharpZero F x₀ 1 u→
      (∀x y,y∈(A'.chart x).target→∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (E a) (E b))→
      ∀(S : Set Q)(B : ℝ),
        (∀z∈S,|c30rTod5PositiveFillingHeightOnOriginalBase (c30rTod5SameOriginalCut e c) d u z|≤B)→
        ∀x:D,x.val.2.val∈S→|u x|≤B := by
  intro d D C Z x₀ i₀ core raw A' F j u charts origin read zero lor S B height x hx
  have even:∀z:c30rTod5SameOriginalCut e c,
      u (actualFillingDoubleIncl d false z)=u (actualFillingDoubleIncl d true z):=
    (c30rTod5_the_solved_old_height_on_its_actual_signed_cut_equals_its_own_reflected_height
      N Qe e c φ X L A R P W wm old terminal q calm core raw A' F j u charts origin read zero lor).2
  obtain ⟨⟨s,z⟩,eq⟩:=x.property
  have xeq:actualFillingDoubleIncl d s z=x:=Subtype.ext eq
  subst x
  have b:|u (actualFillingDoubleIncl d true z)|≤B:=by
    have w:=height z.val hx
    unfold c30rTod5PositiveFillingHeightOnOriginalBase at w
    simpa only [dite_eq_left z.property] using w
  cases s
  · rwa [even z]
  · exact b

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_original_height_bound_on_a_fixed_real_reference_set_is_the_same_bound_on_both_pages_of_its_actual_solved_double
