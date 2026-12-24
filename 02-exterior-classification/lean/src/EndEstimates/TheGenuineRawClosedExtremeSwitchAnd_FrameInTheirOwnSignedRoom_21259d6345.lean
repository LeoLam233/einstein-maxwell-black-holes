import C30RTod6TheOneActualExtremalFixedAlphaWriterAndItsOwnCanonicalCapCarryAllSubcriticalComparisonPowersWithoutAnotherChoiceOfHorizonFields
import C30RTod6EveryTrueCofinalExtremeGraphKeepsAllItsOriginalSubcriticalHeightPowersThroughBothSheetsAndItsActualRoundedCap
import C30RTod5TheRawClosedExtremeShoulderAtTheTrueStationaryOriginAlreadyPaysTheWholeNativePowerFrame
import C30RTod5TheSameExtremeHeadPaysItsActualRetainedPowerFrameImmediatelyOnBothOriginalSheetsR2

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
def C30RTod6ActualExtremeNonpureEndPowerFrameAt (exponent:ℝ)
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
    ActualMaterialPowerSignsAt G ε 1 exponent m true z

set_option maxHeartbeats 0 in
/-- The same original fixed physical sphere bounds all late already-solved
compact sharp sections on their actual two-page extreme end. The two
closed shoulders and both unchanged pages have their own power readers;
the existing pure-cap maximum principle fills the remaining region. -/
theorem c30rTod6_the_two_actual_extreme_shoulders_and_retained_pages_control_every_existing_root_of_the_same_filling_at_its_chosen_original_subcritical_power
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (d₀ start:ℝ)(dp:0<d₀)(exponent:ℝ)(pos:0<exponent)(lt:exponent<1)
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
      C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal i ss x)→
    (∀x∈interior D₀,R.hi i<d x.val.2→
      C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal i ss x)→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,J k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+(1+32*exponent)*(Real.exp (-(e i x.val.2.val).1))^(-exponent):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,pay⟩:=
    c30rTod6_every_actual_solved_extreme_end_of_the_same_cofinal_double_has_a_uniform_original_power_height_for_each_prescribed_subcritical_exponent
      (J:=J) N Qe B e er de sep i d₀ start dp exponent pos lt tail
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
  have real:C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal i ss x:=by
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

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
local notation "Q" => C30RBase H

/-- The power on the actual closed shoulder is measured at the real
center and the same open germ. The radius used by the maximum principle
is read from that log chart, not from a separate glued coordinate. -/
theorem c30rTod6_the_actual_closed_switch_inverse_supplies_its_original_nonpure_frame_for_each_material_power_on_the_same_physical_log_germ
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {c:I→ℝ}{e:∀i,OpenPartialHomeomorph Q (ℝ×Y i)}{φ:I→ℝ→ℝ}
    {X:C30RTod5SamePhysicalCutRadius e c φ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
    {A:ActualFillingOriginalInteriorAndTerminalCharts
       (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T Ω}
    {R:C30RTod5ActualSameTruncationShellRoster A L I}{band:Set ℝ}
    (exponent:ℝ)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
    (old:Bool×Q)(terminal:T)(i:I)(s:ℝ)
    (point:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
    (k:C30RTod5SignedFillIndex H T)(G:Cov2)(f:E→E)(z:E)(ε σ m:ℝ)
    (ep:0<ε)(mp:0<m)(rp:0<z 1)(sig:σ^2=1):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let B:=W.actualWholePhysicalFill old terminal
    point∈(C.chart k).source→
    actualAxisRepack (f z)=(0,C.chart k point)→
    IsUnit (actualChartJacobian f z).det→
    (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O)→
    (G=ᶠ[𝓝 z]fun w=>(actualChartJacobian f w).transpose*B.actualTensor s k (actualAxisRepack (f w)).2*actualChartJacobian f w)→
    (∀w:E,(actualAxisRepack (f w)).1=σ*(w 0)/ε)→
    (∀ᶠ w in 𝓝 z,((e i) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1=-Real.log (ε*w 1))→
    ActualMaterialPowerSignsAt G ε 1 exponent m true z→
    C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal i s point:=by
  intro C B source cent det smooth model time log paid
  have sg:σ=1∨σ=-1:=by
    have h:(σ-1)*(σ+1)=0:=by nlinarith [sig]
    rcases mul_eq_zero.mp h with p|p
    · left; linarith
    · right; linarith
  have atZ:(actualAxisRepack (f z)).2=C.chart k point:=congrArg Prod.snd cent
  have fp:f z=actualAxisRepack.symm (0,C.chart k point):=
    actualAxisRepack.injective (cent.trans (actualAxisRepack.apply_symm_apply _).symm)
  have place:(C.chart k).symm (actualAxisRepack (f z)).2=point:=by
    rw [atZ]
    exact (C.chart k).left_inv source
  have near:∀ᶠ w:E in 𝓝 z,0<w 1:=by
    change ∀ᶠ w:E in 𝓝 z,axisRead 1 w∈Ioi (0:ℝ)
    exact (axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds (show 0<axisRead 1 z from rp))
  have eq:∀ᶠ w in 𝓝 z,(ε*σ)*(f w) 0=w 0+0 ∧
      Real.exp (-((e i) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=ε*w 1:=by
    filter_upwards [near,log] with w wp read
    refine ⟨?_,?_⟩
    · change (ε*σ)*(actualAxisRepack (f w)).1=w 0+0
      rw [time w,add_zero]
      calc
        _=σ^2*(w 0*(ε/ε)):=by ring
        _=w 0:=by rw [sig,div_self ep.ne',mul_one,one_mul]
    · rw [read,neg_neg,Real.exp_log (mul_pos ep wp)]
  have center:=eq.self_of_nhds.2
  rw [place] at center
  exact ⟨k,G,f,z,ε,σ,m,ep,mp,rp,sg,center.symm,source,fp,det,smooth,model,eq,paid⟩

end
end EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
set_option maxHeartbeats 0 in
theorem c30rTod6_the_actual_closed_extreme_switch_at_its_original_stationary_center_keeps_the_whole_signed_power_frame_of_the_chosen_exponent
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (exponent l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun _ _ _ _=>True)
  (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Q₀ A₀ Γ Φ P.eval up tr k (Icc (1/2:ℝ) 1 ×ˢ U) d B ∧
    ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
    let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Q₀ s)
    let ref:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B*ε→(G z).det<0 ∧
        ActualMaterialPowerSignsAt G ε 1 exponent m true z)):
 ∃(Fₗ:Finset ↥c₀.val)(δ m₀ B₀:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B₀ ∧
 ∀ (c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀(σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L (Option ((edgeComponents R₀.sectionSet)))){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (s:ℝ)(sS:s∈Spar)(sI:s∈Icc (0:ℝ) 1)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀k:↥c₀.val,∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
        mfderiv PC PC (chartAt Ω k) x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x))
    (forward:ContMDiffOn PC PC ∞ (θ j.1 j.2) (θ j.1 j.2).source)
    (back:ContMDiffOn PC PC ∞ (θ j.1 j.2).symm (θ j.1 j.2).target)
  (original:∀y∈(θ j.1 j.2).source,
    O.Γ j (1,(θ j.1 j.2) y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,(θ j.1 j.2) y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) v) (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) w)) ∧
    O.Y j (1,(θ j.1 j.2) y)=σ • deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t y)) 0 ∧
    O.W j (1,(θ j.1 j.2) y)=σ • mfderiv PC PC (θ j.1 j.2) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))
  (parameter:∀η∈(θ j.1 j.2).target,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr ((θ j.1 j.2).symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))

    (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
    (installed:∀q x,book.model q s x=F.producesIntrinsicCaps.writtenModel q s x)
    (first:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (last:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (fallback:Bool×C30RBase H)(terminal:Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)
    (b:Bool)(p₀:C30RBase H)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H))),
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    point∈R.physicalRoom (.switch j (b,p₀))→R.lo (R.label j)≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi (R.label j)→ε<δ→
    C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=D) book fallback terminal j.1 s point:=by
 classical
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=ch₀
 letI:CompactSpace (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) (some c₀)):=inferInstanceAs (CompactSpace ↥c₀.val)
 obtain ⟨Fₗ,K,δ,m₀,B₀,dp,mp,bp,pay⟩:=
   every_actual_closed_extreme_switch_point_at_any_clock_time_lies_in_a_paid_launch_window_and_reads_the_original_physical_material_radius_and_the_same_doubled_point e θ (some c₀) P Γ gs gpos l η ηp (fun k:↥c₀.val=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   _ _ uniform
 refine ⟨Fₗ,δ,m₀,B₀,dp,mp,bp,?_⟩
 intro c p φ D L A dom read i₂ j
 letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
 letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
 intro σ sign invP invΦ comm flight event g gp shape orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ ti iso wr forward back original parameter book installed first last fallback terminal b p₀ point ε live below above late
 let T:ℝ:=0
 have ll:R.lo (R.label j)=g*(ε/4):=first.trans (by ring)
 have hh:R.hi (R.label j)=g*(3*ε/4):=last.trans (by ring)
 obtain ⟨k,kf,undo,ys,source,clock,tg,identify,_,inroom,window,ang,deep,small,sg,rp,m,rj,J,ep₁,mm,ep₂,Jb,hp,hj⟩:=
   pay c p D L A dom read R i₂ (b,p₀) g σ gp sign shape point T live ll hh below above late
 let C:=A.closedWrittenDoubleCover.repackNative L
 let w₀:=C.chart (.inr j) point
 let ξ:=(L.symm w₀).1
 let old:=(θ j.1 j.2).symm (L.symm w₀).2
 let side:ℝ:=if ξ<0 then -1 else 1
 let r₀:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let E₀:=chartAt Ω k
 let a:=c30rTod5CanonicalTravelSlots
 let z:=a.symm (σ*ε*T,r₀/ε,E₀ (P.eval (σ*T) old))
 let β:=fun w:E=>(a w).2.2
 let r:=fun w:E=>(a w).2.1
 let y:=fun w:E=>P.eval (-(a w).1/ε) (E₀.symm (β w))
 let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
 let Z:=fun w:E=>(actualAxisRepack (h w)).2
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 let B:=book.physicalRoomBook (b,p₀) j
 let W:=B.physicalFilling
 let location:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i):=.switch j (b,p₀)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
 let Jac:=actualChartJacobian h
 let pos:=fun w:E=>C.chart (W.home location) (pts w)
 let pull:=fun (U:SpaceModel→Matrix Ix4 Ix4 ℝ) (w:E)=>(Jac w).transpose * U (pos w) * Jac w
 let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
 let limiting:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have bt:β z∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall ang))
 have get:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius (A:=A) (L:=L) σ side g ε l η sign sg gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z ang bt ys tg window.1 deep small
 obtain ⟨_,_,_,_,_,_,_,_,dif,unit,tt,sp⟩:=Filter.Eventually.self_of_nhds get
 obtain ⟨m,mp,cmp⟩:=hj.2
 obtain ⟨rawd,modeld,tests⟩:=cmp ε ⟨ep,ep₂⟩ s sI z window
 have jet:=hj.1 ε ⟨ep,ep₂⟩ s sI z window
 have J0:0≤J:=by
   by_contra! bad
   exact (not_lt_of_ge ((norm_nonneg _).trans jet)) (mul_neg_of_neg_of_pos bad ep)
 obtain ⟨activeS,activeSym,price⟩:=c30rTod5_the_same_true_extreme_shoulder_supplies_its_active_first_jet_and_bound_in_the_material_room_with_no_off_chart_assumption
   N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side sg
   up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter
   book installed first last b p₀ z ep ang ys tg inroom window.1 deep small rawd modeld J J0 jet
 obtain ⟨neg,both⟩:=tests active activeS activeSym price
 have slots(w:E):(actualAxisRepack (h w)).1=σ*(axisRead 0 w)/ε ∧ (actualAxisRepack (h w)).2=Z w:=by
   constructor
   · change (actualAxisRepack (actualAxisRepack.symm (_, _))).1=_
     rw [actualAxisRepack.apply_symm_apply] <;> rfl
   · rfl
 have signSide:|side|=1:=by dsimp only [side];split <;> norm_num
 have cz:ContinuousAt Z z:=((actualAxisRepack.continuous.continuousAt.comp (f:=h) dif.continuousAt).snd)
 have rr(w:E):(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4):=by
   dsimp only [Z,h,actualChargedExtremeSignedSwitchInverse]
   simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]
   rfl
 have germ:=each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ e c p θ D L A dom read j g gp shape side signSide Z z cz tg window.1 rr
 have sideN:side≠0:=by
   intro q
   have t:side^2=(0:ℝ)^2:=congrArg (fun x:ℝ=>x^2) q
   exact one_ne_zero ((show (1:ℝ)=side^2 from sg.symm).trans (t.trans (by norm_num)))
 have signedCancel(t d:ℝ):-(σ*(σ*t/d))=(-t)/d:=by
   calc
     _= -(σ^2*(t/d)):=by ring
     _=(-t)/d:=by rw [sign,one_mul,neg_div]
 have sm:∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ h w:=get.mono (fun w h=>by
   have yEq:P.eval (-(σ*(σ*(a w).1/ε))) (E₀.symm (β w))=y w:=
     congrArg (fun t:ℝ=>P.eval t (E₀.symm (β w))) (signedCancel ((a w).1) ε)
   exact (the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
      L σ side g ε sign sideN gp.ne' ep.ne' P flow (θ j.1 j.2) forward back k w h.2.1 (yEq.symm ▸ h.2.2.1)).1)
 obtain ⟨U,sub,Uo,zU⟩:=_root_.mem_nhds_iff.mp sm
 have Us:ContDiffOn ℝ ∞ h U:=fun w hw=>(show ContDiffAt ℝ ∞ h w from sub hw).contDiffWithinAt
 have room:=c30rTod5_the_same_installed_extreme_room_owns_its_three_true_switch_germs_using_only_its_original_angular_target
    N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side sg
    up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso (wr k) forward back original parameter
    book installed first last b p₀ z ep ang ys tg inroom window.1 deep small
 have realEq:active=ᶠ[𝓝 z]fun w=>(Jac w).transpose*(book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) (Z w)*Jac w:=by
   filter_upwards [germ,room.1] with w read hold
   have live:pts w∈R.physicalRoom location:=hold.1
   have eqLocal:=book.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
     (b,p₀) j j (b,p₀) s sS (pts w) live
   have eqGlobal:=book.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
     fallback terminal j (b,p₀) s sS (pts w) live
   have eqTensor:(book.actualWholePhysicalFill (b,p₀) j).actualTensor s (.inr j) (C.chart (.inr j) (pts w))=
        (book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) (C.chart (.inr j) (pts w)):=
     eqLocal.trans eqGlobal.symm
   have atPoint:C.chart (.inr j) (pts w)=Z w:=read.2.1
   change (Jac w).transpose *
       (book.actualWholePhysicalFill (b,p₀) j).actualTensor s (.inr j) (C.chart (.inr j) (pts w)) * Jac w=_
   exact congrArg (fun M:Mat=>(Jac w).transpose*M*Jac w)
     (eqTensor.trans (congrArg (fun x:SpaceModel=>(book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) x) atPoint))
 have here:point∈(C.chart (.inr j)).source:=
   (congrArg (fun x=>x∈(C.chart (.inr j)).source) identify).mp germ.self_of_nhds.1
 exact c30rTod6_the_actual_closed_switch_inverse_supplies_its_original_nonpure_frame_for_each_material_power_on_the_same_physical_log_germ
   (X:=D) exponent book fallback terminal j.1 s point (.inr j) active h z ε σ m ep mp
   ((show 0<(1/2:ℝ) by norm_num).trans_le window.1.1) sign here clock unit ⟨U,Uo,zU,Us⟩ realEq
   (fun w=>(slots w).1) (germ.mono (fun _ hr=>congrArg Prod.fst hr.2.2.2.2.2)) both
end
end EMClassification.C30RSeatEnds

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.RestHarmonic
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6AtExponentPhysicalRetainedFrameOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod6AtExponentPhysicalRetainedFrameCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod6AtExponentPhysicalRetainedFrameCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang

set_option maxHeartbeats 0 in
/-- The retained frame comes from the uncut measured Gaussian and the
literal positive or negative page of this very filling. -/
theorem c30rTod6_the_one_actual_extreme_measurement_head_supplies_both_true_retained_pages_with_each_subcritical_native_power_frame
    [Fintype Ix](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (i:Ix)[CompactSpace ↥i.val](ref:PhysicalReferenceForOneOriginalMark R₀ i)(l exponent:ℝ)(pos:0<exponent)(lt:exponent<1)
    (man:letI:ChartedSpace Ω ↥i.val:=B.ch (some i); IsManifold PC ∞ ↥i.val):
    letI:=B.ch
    letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
    letI:=man
    ∀(tre:↥i.val→ℝ×ℝ×ℝ)(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=↥i.val) N Qe (B.log (some i)) ref.P l)
      (phys:C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R₀ i ref (B.log (some i)) l head X₀ tre),
    ∃η>0,∀(c:Idx→ℝ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(old:Bool×Q)(terminal:Aw),
      let K:=c30rTod5SameOriginalCut B.log c
      let d:=X.radius∘(Subtype.val:K→Q)
      let F:=ActualFillingDouble d
      ∀x:F,x.val.2.val∈(B.log (some i)).source→x.val.2∈R.side (some i)→
        R.hi (some i)<d x.val.2→Real.exp (-((B.log (some i)) x.val.2.val).1)<η→
        C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal (some i) s x:=by
  classical
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
  letI:IsManifold PC ∞ ↥i.val:=man
  intro tre X₀ h phys
  let σ:=orientedStationaryTime h.up 1
  have si:σ^2=1:=by cases e:h.up <;> norm_num [σ,e,orientedStationaryTime]
  have gp(y:↥i.val):0<h.Γ y:=(h.boundΓ y).1
  let log:OpenPartialHomeomorph Q (ℝ×↥i.val):=B.log (some i)
  have logS:ContMDiffOn (RModel.prod PC) CutModel ∞ log.symm log.target:=B.invSmooth (some i)
  obtain ⟨δ,δp,uncut⟩:=
    c30rTod5_the_same_genuine_unchanged_extreme_point_on_either_original_filled_page_pays_its_unscaled_power_frame_from_its_own_retained_cover_alone
      (H:=H) τ Qe R₀ i (ch₀:=B.ch (some i)) (man₀:=man) h.J h.Γ h.Φ ref.P h.up phys.A tre exponent 1 l h.η h.ηp phys.Γsmooth.continuous gp N B.log B.angle
        σ si h.invP h.invΦ h.commute h.flight h.event h.rS.continuous h.rS logS (phys.retainedAt exponent pos lt)
  refine ⟨δ,δp,?_⟩
  intro c φ X L A R band W s sb sc old terminal K d F₀ x xe xs xa small
  obtain ⟨⟨page,k⟩,read⟩:=x.property
  have point:actualFillingDoubleIncl d page k=x:=Subtype.ext read
  have site:k=x.val.2:=congrArg Prod.snd read
  have ke:k.val∈(B.log (some i)).source:=by rw [site];exact xe
  have ks:k∈R.side (some i):=by rw [site];exact xs
  have ka:R.hi (some i)<X.radius k.val:=by rw [site];exact xa
  have sm:Real.exp (-((B.log (some i)) k.val).1)<δ:=by rw [site];exact small
  obtain ⟨G,f,z,r,m,rp,mp,zp,sg,rad,src,cent,det,smo,tim,paid⟩:=
    uncut K X.radius L A R W old terminal k page ke ks ka sm
  have val:=paid s sb sc
  have frame:C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal (some i) s (actualFillingDoubleIncl d page k):=
    ⟨.inl (page,k.val),G s,f,z,r,σ,m,rp,mp,zp,sg,rad,src,cent,det,smo,val.1,tim,val.2⟩
  exact (congrArg (fun q:F₀=>C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal (some i) s q) point).mp frame

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod6_the_two_actual_extreme_shoulders_and_retained_pages_control_every_existing_root_of_the_same_filling_at_its_chosen_original_subcritical_power
#print axioms EMClassification.Tod4.c30rTod6_the_actual_closed_switch_inverse_supplies_its_original_nonpure_frame_for_each_material_power_on_the_same_physical_log_germ
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_closed_extreme_switch_at_its_original_stationary_center_keeps_the_whole_signed_power_frame_of_the_chosen_exponent
#print axioms EMClassification.Tod4.c30rTod6_the_one_actual_extreme_measurement_head_supplies_both_true_retained_pages_with_each_subcritical_native_power_frame
