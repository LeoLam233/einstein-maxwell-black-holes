import C30RTod6TheSamePhysicalClosedAndUnchangedPositiveShouldersPayTheirWholeEndHeightFromItsTrueEvenTwoPageRimTrace
import C30RSeatSpin.OriginalPhysicalTheSameActuallyInstalledCanonicalDoubleReflectsItsOwnWholeSolvedFamilyAndItsTrueRimAnglesR3
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap
open C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe um us ui uy
variable {M:Type um}{S:Type us}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {J:Type ui}[Fintype J]{Y:J→Type uy}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option J
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=J))
local notation "Ω" => (ℝ×ℝ)
local notation "Q₀" => (C30RBase H)
local instance c30rTod6ActualCompactRimToTwoPageOrbitChart : ChartedSpace SpaceModel Q₀:=H.actualOrbitChartedSpace

/-- The original compact reference sphere is chosen before the bands or
solutions. A common bound on that true compact (from the two original causal
events) controls its negative copy by the *installed* reflection of the same
solved root. The cap law then bounds the entire deep end, independently of the
shrinking lower cutoff δₙ. No points off the retained page are assigned an
original spacetime event, and the end value is never maximized over δ. -/
def C30RTod6AnOriginalNondegenerateEndPaysItsWholeShrinkingFamilyFromOneRetainedCompactRim
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)(k:J)(κ:ℝ)
 (Walls:ActualGraphNativeLogClockCollars Q₀ Idx)(d₀ start:ℝ)
 (G:letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
 (tr:∀i:Idx,Ang i→ℝ×ℝ×ℝ)
:Prop:=
 letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
 letI(j:J):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
 letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j)
 let i:Idx:=some k
 let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) tr
 let e:=book.log
 ∃b:ℝ,max start (Walls.start i)<b ∧ Real.exp (-b)<d₀ ∧
 let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Ang i)))
 IsCompact rim ∧
 ∀(c bcut:ℕ→Idx→ℝ)(p:ℕ→Idx→OpenPartialHomeomorph ℝ ℝ)(φ:ℕ→Idx→ℝ→ℝ)
   (X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
   (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q₀)) Q₀ (Sigma Ang) Ω)
   (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) L Idx)
   (δ s:ℕ→ℝ)(dp:∀n,0≤δ n)(sp:∀n,s n∈Icc (δ n) 1)
   (cap:∀n,C30RTod5OriginalAngularCapSeed (R n) (Icc (δ n) (1:ℝ)))
   (W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) L (R n) (Icc (δ n) 1)),
   Tendsto (fun n=>bcut n i) atTop atTop → (∀n,bcut n i+1+Real.log 8<c n i) →
   (∀n j,((A n).terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e (p n) book.angle j).source) →
   (∀n j q,q∈((A n).terminal j).source→((((A n).terminal j q).1).val,((A n).terminal j q).2)=c30rTod5PhysicalRimChart e (p n) book.angle j q.val) →
   (∀n a q,q∈((A n).core a).source→q.val∈(extChartAt CutModel a).source ∧ L ((A n).core a q)=(extChartAt CutModel a) q.val) →
   (∀n,(R n).side i=Subtype.val ⁻¹' (e i).source) → (∀n,(R n).label=Sigma.fst) →
   (∀n t,φ n i t=(cap n).gapUnits i*(Real.exp (-t)-Real.exp (-c n i))) →
   (∀n,(p n i).source=Ioi (bcut n i)) → (∀n t,p n i t=φ n i t) →
   (∀n j,(W n).model j=(cap n).producesIntrinsicCaps.writtenModel j) →
   (∀n,(cap n).kind i=.nondegenerate ∧ (cap n).timeUnits i=1 ∧ (cap n).κ i=κ ∧
          (cap n).scale i=4*Real.exp (-c n i) ∧
          (R n).lo i=(cap n).gapUnits i*(4*Real.exp (-c n i))/4 ∧ (R n).hi i=3*(cap n).gapUnits i*(4*Real.exp (-c n i))/4) →
   (∀n (x:Y k)(t:ℝ)(v:Ω),v∈(book.angle (some k) x).target→t∈Icc (δ n) 1→
       let j:Sigma Ang:=⟨some k,x⟩;
       (cap n).Γ j (t,v)=G'.capGamma book.angle j (t,v) ∧
       (cap n).γ j (t,v)=G'.capScreen book.angle j (t,v) ∧
       (cap n).Y j (t,v)=G'.capY book.angle j (t,v)) →
   ∀(old:Bool×Q₀)(term:Sigma Ang),
   let K:ℕ→Set Q₀:=fun n=>c30rTod5SameOriginalCut e (c n)
   let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q₀)
   let D:=fun n=>ActualFillingDouble (d n)
   let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative L
   letI(n:ℕ):ChartedSpace SpaceModel (D n):=(C n).sameChartedSpace (d n)
   letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
   let Z:=fun n=>(W n).actualWholePhysicalFill old term
   ∀[∀n,T2Space (D n)][∀n,CompactSpace (D n)][∀n,Nonempty (D n)][∀n,PreconnectedSpace (D n)]
   [∀n,MeasurableSpace (D n)][∀n,BorelSpace (D n)][∀n,SecondCountableTopology (D n)]
   (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
   (j:∀n,D n→C30RTod5SignedFillIndex H (Sigma Ang)) [∀n,IsFiniteMeasure (A' n).volume],
   (∀n x,(A' n).chart x=(C n).chart (j n x)) →
   (∀n t,t∈Icc (δ n) 1→∀x y,(F n).G t x y=(Z n).actualTensor t (j n x) y) →
   (∀n t,t∈Icc (δ n) 1→∀x y,y∈((A' n).chart x).target→∃J':SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 ((F n).G t x y) a b=graphMinkowskiPair (J' a) (J' b)) →
   (∀n t,t∈Icc (δ n) 1→∃p, (F n).G t p ((A' n).chart p p) 0 0<0) →
   ∀(P:∀n,OpenPartialHomeomorph Q₀ (D n))
     (incl:∀n q,q∈(P n).source→∃hq:q∈K n,P n q=actualFillingDoubleIncl (d n) true ⟨q,hq⟩)
     (ref:∀n,D n)(u:∀n,D n→ᵇℝ),
   (∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n)) →
   (∃A₀:ℝ,∀ᶠn in atTop,∀q∈rim,q∈(P n).source ∧ |u n (P n q)|≤A₀) →
   ∃M≥0,∀ᶠn in atTop,∀x:D n,x.val.2.val∈(e i).source→b≤(e i x.val.2.val).1→|u n x|≤M

theorem c30rTod6_the_same_positive_end_receives_one_two_page_height_bound_for_all_of_its_shrinking_band_roots_from_the_true_compact_sphere_values_and_the_actual_installed_caps
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)(k:J)(κ:ℝ)(kp:0<κ)
 (Walls:ActualGraphNativeLogClockCollars Q₀ Idx)(d₀ start:ℝ)
 (G:letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
 (tr:∀i:Idx,Ang i→ℝ×ℝ×ℝ)
 (positive:letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j);
      C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N Qe book k κ Walls d₀ start G tr):
 C30RTod6AnOriginalNondegenerateEndPaysItsWholeShrinkingFamilyFromOneRetainedCompactRim N Qe book k κ Walls d₀ start G tr:=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
  letI(j:J):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j)
  let i:Idx:=some k
  let e:=book.log
  unfold C30RTod6AnOriginalNondegenerateEndPaysItsWholeShrinkingFamilyFromOneRetainedCompactRim
  obtain ⟨b,beginAt,short,compact,belongs,all⟩:=positive
  let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Ang i)))
  refine ⟨b,beginAt,short,compact,?_⟩
  intro c bcut p φ X L A R δ s dp sp cap W grows early dom written core side tag gap ps samep install rate angles old term K d D C Z
  letI(n:ℕ):ChartedSpace SpaceModel (D n):=(C n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
  intro _ _ _ _ _ _ _ A' F j _ atlas field lor outside P inc ref u sol compactHeight
  obtain ⟨a,bounded⟩:=compactHeight
  refine ⟨max 0 a+5*(Real.exp (-b))^(1/2:ℝ),add_nonneg (le_max_left _ _)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.exp_pos _).le _)),?_⟩
  filter_upwards [bounded,grows.eventually (eventually_ge_atTop b)] with n trace later
  have logle:Real.log 4≤Real.log 8:=Real.log_le_log (by norm_num) (by norm_num)
  have late:b+Real.log 4<c n i:=by linarith only [later,early n,logle]
  have one:(1:ℝ)∈Icc (δ n) 1:=⟨(sp n).1.trans (sp n).2,le_rfl⟩
  have spos:s n∈Icc (0:ℝ) 1:=⟨(dp n).trans (sp n).1,(sp n).2⟩
  have chart (x:D n):(A' n).chart x∈IsManifold.maximalAtlas CutModel ∞ (D n):=by
    rw [atlas n x]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j n x,rfl⟩
  have he (x:D n):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A' n).chart x).symm ((A' n).chart x).target:=
    contMDiffOn_symm_of_mem_maximalAtlas (chart x)
  have hq (x:D n):ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ ((A' n).chart x) ((A' n).chart x).source:=
    contMDiffOn_of_mem_maximalAtlas (chart x)
  have reflection:=c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles
    N Qe (d n) (A n) L (R n) (Icc (δ n) 1) (W n) (cap n) (install n) old term
    (A' n) (F n) (j n) (atlas n) (field n) he hq (lor n) (outside n)
  have even:=reflection.2.1 (s n) (sp n) (ref n) (u n) (sol n)
  have ppow(t:ℝ):p n i t=(cap n).gapUnits i*(Real.exp (-t)-Real.exp (-c n i)):=
    (samep n t).trans (gap n t)
  let deep:Set (D n):={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
  have rimBound (x:D n)(hx:x∈deep)(whereAt:(e i x.val.2.val).1=b):|u n x|≤max 0 a:=by
    have qR:x.val.2.val∈rim:=belongs _ hx.1 whereAt
    obtain ⟨⟨hand,q⟩,eqp⟩:=x.property
    have xe:actualFillingDoubleIncl (d n) hand q=x:=Subtype.ext eqp
    have qsame:q.val=x.val.2.val:=congrArg (fun z:ℝ×K n=>z.2.val) eqp
    have qr:q.val∈rim:=by rw [qsame]; exact qR
    have qt:=trace q.val qr
    obtain ⟨hit,pOn⟩:=inc n q.val qt.1
    have pEq:P n q.val=actualFillingDoubleIncl (d n) true q:=pOn
    have plus:|u n (actualFillingDoubleIncl (d n) true q)|≤max 0 a:=by
      rw [←pEq]
      exact qt.2.trans (le_max_right _ _)
    rw [←xe]
    cases hand with
    | true=>exact plus
    | false=>
      have parity:=even (actualFillingDoubleIncl (d n) true q)
      rw [actualFillingDouble_reflection_reads_same_incl,show (!true)=false by rfl] at parity
      rw [parity]
      exact plus
  have r:=rate n
  have bound:=all (c n) (bcut n) (p n) (φ n) (X n) L (A n) (R n) (Icc (δ n) 1)
    (cap n) (W n) one (s n) (sp n) spos late later (dom n) (written n) (core n)
    (side n) (tag n) (gap n) (ps n) ppow (install n) r.1 r.2.1 r.2.2.1 r.2.2.2.1
    r.2.2.2.2.1 r.2.2.2.2.2 (angles n) old term (A' n) (F n) (ref n) (u n) (sol n)
    he (j n) (atlas n) (field n (s n) (sp n)) (max 0 a) rimBound
  exact fun x xs xd=>bound x ⟨xs,xd⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_positive_end_receives_one_two_page_height_bound_for_all_of_its_shrinking_band_roots_from_the_true_compact_sphere_values_and_the_actual_installed_caps
