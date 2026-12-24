import C30RTod6OneOriginalReferenceSphereBoundsEveryActualPositiveSharpSolvedHeightOnTheWholeTwoPageFiniteEndFromItsOwnAngularCapAndGenuineUnroundedMaterialFrames
import C30RTod6EachTrueStrictlyRetainedOrdinaryOrMixedFinitePointOwnsItsSingleOriginalNormalPowerFrameAndDensityForAllParametersOnBothActualFilledPages
import C30RTod6AllTheGenuineOrdinaryAndMixedPositiveClosedShouldersRequireOnlyTheTrueChartTargetRankOneReadInTheVerySameInstalledPhysicalFilling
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
set_option backward.isDefEq.respectTransparency false

/-- Use the measurements of the installed closed switch at both interfaces and
of the genuinely unmodified end on its strictly exterior side. The three regions
cover the entire joined end. Only the true timelike travel to the fixed section
enters the bound; no native curvature at the compact solver's arbitrary chart
is requested. -/
theorem c30rTod6_the_actual_positive_cap_both_closed_shoulders_and_both_original_retained_pages_control_the_whole_end_of_the_same_solved_parameter_graph_from_travel_only_to_one_fixed_rim
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (κ d₀ start:ℝ)(kp:0<κ)(dp:0<d₀)
    (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
    ∃ b:ℝ, max start (B.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (θ:∀k,Y k→OpenPartialHomeomorph (Y k) Ω)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Y k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.nondegenerate→
    P.timeUnits i=1→P.κ i=κ→P.scale i=4*Real.exp (-c i)→R.lo i=P.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(a:Y i),let j:Σk,Y k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>P.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>P.γ j (ss,θ))
      let Y':=fun θ:Ω=>P.Y j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,Y k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    (∀x∈interior D₀,∀(k:Y i)(a:Bool×Q),x∈R.physicalRoom (.switch ⟨i,k⟩ a)→
      R.lo i≤d x.val.2→d x.val.2≤R.hi i→∃m>0,∃(C₀:ℝ)(lim:Y i→Ω→Cov2),
      C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit W old terminal (e i) x ss (4*Real.exp (-c i)) 1 (1/2) m C₀ lim)→
    (∀x∈interior D₀,R.hi i<d x.val.2→C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand W old terminal (e i) x 1 (1/2))→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Y k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀(dir:C30RTod5PhysicalFutureAffineColumn A' F ss),
    (∃p:D,let y:=A'.chart p p;let G:=(F.nativeSharp ss).metricAt 0 p;let z:=actualFillingNativeADMRead p y
       let W':=actualAxisRepack.symm ((1:ℝ),dir.v p y)
       chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W' (eAxis 0)<0)→
    ∀B₀:ℝ,
    (∀x∈D₀,(e i x.val.2.val).1=b→
       C30RTod5TrueSharpFilledTimelikeChain A' F ss dir (-B₀,base) (0,x) ∧
       C30RTod5TrueSharpFilledTimelikeChain A' F ss dir (0,x) (B₀,base))→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,pay⟩:=
    c30rTod6_one_fixed_original_positive_gravity_rim_controls_the_entire_end_of_every_actual_parameter_solved_height_with_its_common_square_root_price
      (J:=Y) N Qe B e er de sep i κ d₀ start kp dp tail
  refine ⟨b,early,small,?_⟩
  intro r₀ rim
  refine ⟨rimC,rimRead,?_⟩
  intro c bcut p θ φ X L A R band P W ss hs par late deep dom rd side tag gap ps prad install kind clock gravity scale low angular
    old terminal K d D C Z D₀ tst pre closed uncut
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  apply pay c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock gravity scale angular old terminal
  intro x interior inside
  have xD:x∈D₀:=interior_subset interior
  have isCut:(e i x.val.2.val).1≤c i:=by
    apply le_of_not_gt
    intro beyond
    exact x.val.2.property (Set.mem_iUnion.mpr ⟨i,xD.1,beyond⟩)
  let ε:=4*Real.exp (-c i)
  have ep:0<ε:=mul_pos (by norm_num) (Real.exp_pos _)
  have clipped:X.radius x.val.2.val=min 1 (max 0 (P.gapUnits i*(Real.exp (-((e i) x.val.2.val).1)-Real.exp (-c i)))):=by
    rw [X.exactClippedRadius i _ xD.1,gap]
  have isRange:Real.exp (-((e i) x.val.2.val).1)∈Icc (ε/2) r₀:=by
    have lo:P.gapUnits i*ε/4≤X.radius x.val.2.val:=low ▸ inside
    have lower:=c30rTod5_the_actual_plain_positive_radius_is_in_the_unrounded_height_germ_at_the_entire_genuine_transition_and_retained_side
      (e i) (c i) (P.gapUnits i) ε (P.gapUnitsPos i) ep rfl x.val.2.val xD.1 isCut X.radius clipped lo
    exact ⟨lower.1,Real.exp_le_exp.mpr (neg_le_neg xD.2)⟩
  by_cases shoulder:d x.val.2≤R.hi i
  · have xi:x.val.2∈R.side i:=by rw [side];exact xD.1
    obtain ⟨⟨k,a⟩,key,anchor,insideRoom⟩:=(c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R i x xi).2.1 inside shoulder
    have ki:k=i:=by rw [tag] at anchor;exact anchor
    subst k
    obtain ⟨m,mp,C₀,lim,chart⟩:=closed x interior a key insideRoom inside shoulder
    obtain ⟨k,center,f,z,σ,G,eps,zp,sign,atR,chartMem,atX,det,op,same,actual,_,prices⟩:=chart
    have hereR:ε*z 1=Real.exp (-((e i) x.val.2.val).1):=atR
    have isActual:ε*z 1∈Icc (ε/2) r₀:=by rw [hereR];exact isRange
    refine ⟨.inr ⟨i,k⟩,G,f,z,ε,σ,0,m,eps,mp,zp,sign,chartMem,atX,det,op,isActual,actual,?_,prices⟩
    simpa only [add_zero] using same
  · obtain ⟨k,f,z,δ,σ,m,written,δp,mp,zp,sign,atR,chartMem,atX,det,op,same,read⟩:=uncut x interior (lt_of_not_ge shoulder)
    obtain ⟨actual,prices⟩:=read ss hs par
    refine ⟨k,written ss,f,z,δ,σ,0,m,δp,mp,zp,sign,chartMem,atX,det,op,by simpa only [atR] using isRange,actual,?_,prices⟩
    simpa only [add_zero] using same
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_positive_cap_both_closed_shoulders_and_both_original_retained_pages_control_the_whole_end_of_the_same_solved_parameter_graph_from_travel_only_to_one_fixed_rim
