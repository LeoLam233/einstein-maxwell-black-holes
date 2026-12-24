import C30RTod5TheSameUnchangedExtremeCutPaysTheWholeJoinedPhysicalHeightFromOneRealReferenceRadiusOnBothPagesAtEveryActualSharpParameterR2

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
variable {J:I→Type*}
local notation "Q" => C30RBase H
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- The actual physical, uncut comparison radius in one real chart away
from the pure cap. This is a datum on a specified filled point, not a
second model or an abstract orbit inequality. -/
def C30RTod5ActualExtremeNonpureEndPowerFrame
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {c:I→ℝ}{e:∀i,OpenPartialHomeomorph Q (ℝ×Y i)}{φ:I→ℝ→ℝ}
    {X:C30RTod5SamePhysicalCutRadius e c φ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
    {A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T Ω}
    {R:C30RTod5ActualSameTruncationShellRoster A L I}{band:Set ℝ}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
    (old:Bool×Q)(terminal:T)(i:I)(s:ℝ)
    (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))):Prop:=
  let C:=A.closedWrittenDoubleCover.repackNative L
  let Z:=W.actualWholePhysicalFill old terminal
  ∃(k:C30RTod5SignedFillIndex H T)(G:Cov2)(f:E→E)(z:E)(ε σ m:ℝ),
    0<ε ∧ 0<m ∧ 0<z 1 ∧ (σ=1 ∨ σ= -1) ∧
    ε*z 1=Real.exp (-((e i) x.val.2.val).1) ∧ x∈(C.chart k).source ∧
    f z=actualAxisRepack.symm (0,C.chart k x) ∧ IsUnit (actualChartJacobian f z).det ∧
    (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O) ∧
    (G=ᶠ[𝓝 z]fun w=>(actualChartJacobian f w).transpose*Z.actualTensor s k (actualAxisRepack (f w)).2*actualChartJacobian f w) ∧
    (∀ᶠ w in 𝓝 z,(ε*σ)*(f w) 0=w 0+0 ∧
      Real.exp (-((e i) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=ε*w 1) ∧
    ActualMaterialPowerSignsAt G ε 1 (1/2) m true z

set_option maxHeartbeats 0 in
/-- The same original fixed physical sphere bounds all late already-solved
compact sharp sections on their actual two-page extreme end. The two
closed shoulders and both unchanged pages have their own power readers;
the existing pure-cap maximum principle fills the remaining region. -/
theorem c30rTod5_the_true_closed_shoulders_and_unchanged_extreme_pages_pay_their_whole_solved_height_on_the_same_fixed_original_reference_sphere
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (d₀ start:ℝ)(dp:0<d₀)
    (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
    ∃ b:ℝ, max start (B.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (θ:∀k,J k→OpenPartialHomeomorph (Y k) Ω)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,J k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.degenerate→
    P.timeUnits i=1→P.scale i=4*Real.exp (-c i)→R.lo i=P.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(a:J i),let j:Σk,J k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>P.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>P.γ j (ss,θ))
      let Y':=fun θ:Ω=>P.Y j (ss,θ)
      let V:=fun θ:Ω=>P.W j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ V z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (V z)=0 ∧ fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • V y) z=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,J k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    (∀x∈interior D₀,∀(j:J i)(a:Bool×Q),x∈R.physicalRoom (.switch ⟨i,j⟩ a)→
      R.lo i≤d x.val.2→d x.val.2≤R.hi i→
      C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i ss x)→
    (∀x∈interior D₀,R.hi i<d x.val.2→
      C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i ss x)→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,J k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+17*(Real.exp (-(e i x.val.2.val).1))^(-(1/2:ℝ)):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,pay⟩:=
    c30rTod5_one_fixed_original_extreme_reference_sphere_controls_the_same_solved_height_by_its_true_inverse_square_root_power_on_both_filled_pages_at_each_parameter
      (J:=J) N Qe B e er de sep i d₀ start dp tail
  refine ⟨b,early,small,?_⟩
  intro rim
  let r₀:ℝ:=Real.exp (-b)
  refine ⟨rimC,rimRead,?_⟩
  intro c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock scale low angular
    old terminal K d D C Z D₀ tst pre closed uncut
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  apply pay c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock scale angular old terminal
  intro x intr inside
  have xD:x∈D₀:=interior_subset intr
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
  have real:C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i ss x:=by
    by_cases shoulder:d x.val.2≤R.hi i
    · have xi:x.val.2∈R.side i:=by rw [side];exact xD.1
      obtain ⟨⟨k,a⟩,key,anchor,insideRoom⟩:=
        (c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R i x xi).2.1 inside shoulder
      have ki:k=i:=by rw [tag] at anchor;exact anchor
      subst k
      exact closed x intr a key insideRoom inside shoulder
    · exact uncut x intr (lt_of_not_ge shoulder)
  obtain ⟨k,G,f,z,δ,σ,m,δp,mp,zp,sign,atR,chartMem,atX,det,op,metric,clock',prices⟩:=real
  refine ⟨k,G,f,z,δ,σ,0,m,δp,mp,zp,sign,chartMem,atX,det,op,?_,metric,clock',prices⟩
  rw [atR]
  exact isRange

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_closed_shoulders_and_unchanged_extreme_pages_pay_their_whole_solved_height_on_the_same_fixed_original_reference_sphere
