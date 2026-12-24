import C30RTod6TheActualCountedPositiveGravityMemberOfTheSameSharpFillingPaysItsOriginalCorotatingTimeDirectionEverywhereOnTheClosedShoulderAtAllParametersWithoutSeparatelySuppliedWritersR2
import C30RTod5TheOneTrueFarHeadAndEachOriginalClosedHarmonicShoulderSelectTheirActualReceivingChartForTheWholePositiveFamilyR2
import C30RTod5TheActualCofinalRadiusMakesItsRealObserverBuffersClosedAndKeepsTheEntireEarlierCausalFootprintUnroundedR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Fintype I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle Y))
local instance : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace

/-- A closed shoulder is tested in a genuine receiving chart at the
actual point, using the stationary minus the original angular drift
of that same installed cap. -/
def C30RTod5OneActualClosedShoulderPaysItsPhase
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y}{c:Idx→ℝ}{φ:Idx→ℝ→ℝ}
    {X:C30RTod5SamePhysicalCutRadius B.log c φ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
    {A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω}
    {R:C30RTod5ActualSameTruncationShellRoster A L Idx}{S₀:Set ℝ}
    (P:C30RTod5OriginalAngularCapSeed R S₀)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (old:Bool×Q)(terminal:Aw)(i:Idx) : Prop :=
    ∀s∈S₀,∀(x:ActualFillingDouble
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
      x.val.2∈R.side i→R.lo i≤X.radius x.val.2.val→X.radius x.val.2.val≤R.hi i→
      ∃j:Ang i,(B.log i x.val.2.val).2∈(B.angle i j).source ∧
        let y:=(A.closedWrittenDoubleCover.repackNative L).chart (.inr ⟨i,j⟩) x
        let V:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (s,y)))
        actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr ⟨i,j⟩) y) V V<0

set_option maxHeartbeats 0 in
/-- From the same chosen physical marked positive caps, take one common
cofinal threshold. At a later cut nothing is chosen again. In particular
the old core chart credential is taken from this very W, and the exact
signed radial change follows from the very same physical gap normalization. -/
theorem c30rTod5_one_cofinal_threshold_pays_the_actual_closed_shoulders_of_all_three_positive_gravity_types_in_the_same_installed_filling
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(κ:I→ℝ)
    (phys:∀i:I,0<κ i→C30RTod6TheOneActualPositiveCapHasItsOwnPhysicalSwitchAtEveryParameter N Qe B i (κ i) G trace)
    (b c:ℕ→Idx→ℝ)(bc:∀n i,b n i+1+Real.log 8<c n i)
    (late:∀i:I,Tendsto (fun n=>c n (some i)) atTop atTop)
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (rooms:∀i,(C.room i:Set Q)=(B.log i).source)(reads:∀i,C.depth i=fun q=>(B.log i q).1)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(δ:ℝ)(d0:0≤δ)(d1:δ≤1):
    letI:=B.ch
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) trace
    ∀ᶠ n in atTop,
    ∀(φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log (c n)→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
      (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ))),
      (∀i,C.start i≤b n i)→
      (∀i,StrictAnti (φ i) ∧ φ i (b n i)=1 ∧ ∀x,p i x=φ i x)→
      (∀i x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
        p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i)))→
      (∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)→
      (∀i,
        let g:=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
        let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
        R.lo i=g*(if c30rTod5IsOriginalAFLabel i then eps else eps/4) ∧
        R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*eps else 3*eps/4) ∧
        R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps))→
      R.label=Sigma.fst→
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)→
      (∀i:I,P.kind (some i)= (if κ i=0 then .degenerate else .nondegenerate) ∧
        P.κ (some i)=κ i ∧ P.scale (some i)=c30rTod5OriginalRatioScale false (c n (some i)) ∧
        P.gapUnits (some i)=(c30rTod5PhysicalDepthGap false (c n (some i)) (b n (some i)))⁻¹ ∧
        P.timeUnits (some i)=1)→
      (∀j z,P.Γ j z=G'.capGamma B.angle j z ∧ P.γ j z=G'.capScreen B.angle j z ∧ P.Y j z=G'.capY B.angle j z)→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      ∀ old terminal i,0<κ i→C30RTod5OneActualClosedShoulderPaysItsPhase N Qe (B:=B) P W old terminal (some i):=by
  classical
  letI:=B.ch
  intro G'
  have common:∀ᶠ n in atTop,∀ i:I,∀ h:0<κ i,
      c30rTod5OriginalRatioScale false (c n (some i))<(phys i h).choose:=by
    have each(i:{i:I//0<κ i}):∀ᶠ n in atTop,
        c30rTod5OriginalRatioScale false (c n (some i.val))<(phys i.val i.property).choose:=by
      have wp:0<(phys i.val i.property).choose:=(phys i.val i.property).choose_spec.1
      have t:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (late i.val))
      have z:Tendsto (fun n=>c30rTod5OriginalRatioScale false (c n (some i.val))) atTop (𝓝 0):=by
        simpa [c30rTod5OriginalRatioScale,c30rTod5PhysicalDepthRadius] using t.const_mul (4:ℝ)
      exact z.eventually (gt_mem_nhds wp)
    exact (Filter.eventually_all.mpr each).mono (fun _ h i p=>h ⟨i,p⟩)
  filter_upwards [common] with n nw
  intro φ p v X A R P W starts prices ratio sides scale label dom read kind fields installed old terminal i hi
  have closed(k:Idx):IsClosed {q:Q|q∈(B.log k).source ∧ b n k≤(B.log k q).1}:=by
    have h:=C.closedHigh k (b n k) (starts k)
    rw [rooms k,reads k] at h
    exact h
  have price(k:Idx)(d:ℝ):let σ:ℝ:=if c30rTod5IsOriginalAFLabel k then 1 else -1
      φ k d=v k*(Real.exp (σ*d)-Real.exp (σ*c n k)):=((prices k).2.2 d).symm.trans (ratio k d)
  have geo:=c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
    B.log (b n) (c n) (bc n) c30rTod5IsOriginalAFLabel φ v (fun k=>(prices k).2.1)
    (fun k=>(prices k).1) price closed X A L R sides (fun k=>(scale k).2.2)
  obtain ⟨ki,kap,sc,gp,tm⟩:=kind i
  have ki':P.kind (some i)=.nondegenerate:=by simpa only [ne_of_gt hi,if_false] using ki
  have row(t:ℝ):p (some i) t=P.gapUnits (some i)*(Real.exp (-t)-Real.exp (-(c n (some i)))):=by
    rw [(prices (some i)).2.2 t,geo.2.1 (some i) t,gp]
    rfl
  have afSome:c30rTod5IsOriginalAFLabel (some i)=false:=rfl
  have low:R.lo (some i)=P.gapUnits (some i)*P.scale (some i)/4:=by
    rw [(scale (some i)).1,gp,sc,afSome]; simp only [Bool.false_eq_true,ite_false];ring
  have high:R.hi (some i)=3*P.gapUnits (some i)*P.scale (some i)/4:=by
    rw [(scale (some i)).2.1,gp,sc,afSome]; simp only [Bool.false_eq_true,ite_false];ring
  intro s ss x xs h₁ h₂
  exact (phys i hi).choose_spec.2 (c n) p φ X L A R (Icc δ (1:ℝ)) P W ⟨d1,le_rfl⟩ s
    ss ⟨d0.trans ss.1,ss.2⟩ (nw i hi) dom read W.native label row installed ki' tm kap sc low high
    (fun j t z _ _=>let Z:=fields ⟨some i,j⟩ (t,z);⟨Z.1,Z.2.1,Z.2.2⟩) old terminal x xs h₁ h₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_cofinal_threshold_pays_the_actual_closed_shoulders_of_all_three_positive_gravity_types_in_the_same_installed_filling
