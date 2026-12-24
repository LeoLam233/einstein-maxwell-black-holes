import C30RTod5TheTwoOriginalPowerBarriersCompareTheSameActuallySolvedHeightOnTheEntirePhysicalJoinedEndWithOnlyTheTrueRimBoundR3
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift
import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The actual solved old graph uses its very same chosen smooth
atlas, induced weight and nonlinear physical filling. The physical
two signs at each point are transported to this old solver without
changing either the written graph or the true spacetime parameter.
The entire joined end then has the quantitative height for its one
even profile, with no boundary condition on the joined sphere. -/
theorem c30rTod5_the_fixed_actual_signed_solver_and_its_own_capped_end_get_the_same_entire_two_sided_comparison_height_from_one_true_reference_rim
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T Ω)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L I)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R ({(1:ℝ)}:Set ℝ))
    (old:Bool×Q)(terminal:T)(i:I)(b:ℝ)(early:B.start i≤b)(bc:b<c i)
    (ℓ:ℝ)(lp:0<ℓ)(read:∀s,φ i s=ℓ*(Real.exp (-s)-Real.exp (-c i)))
    (h:ℝ→ℝ)(R₀ B₀:ℝ)(Rr:Real.exp (-b)<R₀)
    (hs:ContDiffOn ℝ ∞ h (Ioo (-R₀) R₀))
    (even:∀r∈Ioo (-R₀) R₀,h (-r)=h r)
    (endVal:h (Real.exp (-b)-Real.exp (-c i))=B₀)
    (bound:ℝ→ℝ)(hBound:∀r∈Icc (Real.exp (-c i)) (Real.exp (-b)),h (r-Real.exp (-c i))≤bound r):
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let q:D→Q:=fun x=>x.val.2.val
    let D₀:Set D:={x|q x∈(e i).source ∧ b≤(e i (q x)).1}
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base 1 u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H T),
    (∀x,A'.chart x=C.chart (j x))→(∀x z,F.G 1 x z=Z.actualTensor 1 (j x) z)→
    (∀x∈D₀,(e i (q x)).1=b→|u x|≤B₀)→
    (∀x∈interior D₀,OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (e i) h (Real.exp (-c i)) x (j x))→
    ∀x∈D₀,|u x|≤h (Real.exp (-((e i) (q x)).1)-Real.exp (-c i)) ∧
      |u x|≤bound (Real.exp (-((e i) (q x)).1)) := by
  intro K d D C Z q D₀ A' F base u solved inv j charts same rim signs
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  obtain ⟨_,sm,price⟩:=F.the_same_normalized_sharp_zero_pays_every_native_room_input base 1 u inv solved
  have native(p:D):ContDiffOn ℝ 2 ((u:D→ℝ)∘(A'.chart p).symm) (A'.chart p).target:=(sm p).of_le (by simp)
  let f:=F.nativeSharp 1
  have gEq(p:D):f.metricAt 0 p=fun z=>Z.actualTensor 1 (j p) (actualAxisRepack z).2:=by
    funext z
    let y:=(actualAxisRepack z).2
    have e:f.metricAt 0 p z=f.metricAt 0 p (actualFillingNativeADMRead p y):=by
      unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (e.trans (F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y)).trans (same p y)
  let U:D→ℝ:=fun x=>h (Real.exp (-((e i) (q x)).1)-Real.exp (-c i))
  have data(x:D)(hx:x∈interior D₀):=
    signs x hx
  refine c30rTod5_the_real_original_solved_graph_is_trapped_on_its_whole_actual_joined_end_by_the_one_chosen_even_power_profile
    B e er de sep c φ X i b early bc ℓ lp read h R₀ B₀ Rr hs even endVal bound hBound
    A' f 0 u u.continuous.continuousOn native (price 0).1 (price 0).2 rim ?_
  intro x hx
  let y:=A'.chart x x
  have xS:x∈(A'.chart x).source:=A'.memSource x
  have xs:x∈(C.chart (j x)).source:=charts x ▸ xS
  have Lr:∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀v w,actualFillingPair4 (f.metricAt 0 x (actualFillingNativeADMRead x y)) v w=graphMinkowskiPair (J v) (J w):=by
    rw [F.nativeSharpReadsAllOriginalMetricSlots,same]
    have yy:y=C.chart (j x) x:=congrArg (fun z:OpenPartialHomeomorph D SpaceModel=>z x) (charts x)
    rw [yy]
    exact (Z.physical_sign_and_frame W.one (i:=j x) ((C.chart (j x)).map_source xs)).2.2
  refine ⟨x,xS,?_,Lr,?_,?_,?_,?_⟩
  all_goals
    have v:=data x hx
    unfold OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt at v
    dsimp only at v ⊢
    simp only [gEq,charts,actualFillingNativeADMRead,c30rHeightSlope] at v ⊢
    first
      | exact v.1
      | exact v.2.2.1
      | exact v.2.1
      | exact v.2.2.2.2
      | exact v.2.2.2.1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_actual_signed_solver_and_its_own_capped_end_get_the_same_entire_two_sided_comparison_height_from_one_true_reference_rim
