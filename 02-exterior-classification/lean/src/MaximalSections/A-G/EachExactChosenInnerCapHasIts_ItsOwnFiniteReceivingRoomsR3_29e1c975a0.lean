import C30RTod5EveryLateInstalledCofinalCutCarriesItsExactOldGraphSolverWithNoIndependentCutOrAngularPhaseR5
import C30RTod5TheActualCompactClockZeroAngleHasOneFiniteChoiceOfCompactReceivingSubroomsAndOneWidthForItsOwnPhysicalConditions
import C30RTod5OneFixedOrdinaryPositiveCapAndItsOriginalGaussianRoomPayTheActualClosedSwitchWithoutAnotherVelocityOrScreenR2
import C30RTod5OneFixedExtremePhysicalCapPaysTheSameActiveClosedSwitchWithItsTwoOriginalCorotatingAngularLegsR3
import C30RTod5OneFixedActualMixedCapAndItsOwnReceivingRoomPayTheActiveSwitchDirectionAtEveryOriginalAngleInItsCompactRoomR2

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Metric ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)

def C30RTod5ActualOldInnerPhysicalTravel {Y₀:Type*}[TopologicalSpace Y₀][ChartedSpace Ω Y₀]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×Y₀))(l κ:ℝ)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles Y₀)(phase:C30RTod5ActualCommonCapAngularPhase X):Prop :=
  ∃w>0,∀s>l,Real.exp (-s)<w→∀y:Y₀,
    let speed:=if κ=0 then phase.ang+Real.exp (-s)*phase.drift else phase.ang
    let curve (t:ℝ):M:=(N.product (t,e.symm (s,phase.action.eval (-speed*t) y))).val
    H.g (curve 0) (velocity curve 0) (velocity curve 0)<0

/-- The later cut is free, but this is its literal seed and active
physical switch, read in one fixed genuine receiving angle. -/
def C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i:Idx,OpenPartialHomeomorph Q (ℝ×Ang i))
    (θ:∀i:Idx,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (i:I) [ChartedSpace Ω (Y i)](j:Y i)(κ width:ℝ)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(U:Set (Y i)):Prop :=
  letI:Fintype Idx:=Fintype.ofFinite Idx
  let a:Aw:=⟨some i,j⟩
  ∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
    (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (F:C30RTod5OriginalAngularCapSeed R S₁),
    let K:=c30rTod5SameOriginalCut e c
    let d:=D.radius∘(Subtype.val:K→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c (some i))
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) →
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=
      c30rTod5PhysicalRimChart e p θ j q.val) →
    (∀j,W.model j=F.producesIntrinsicCaps.writtenModel j) →
    ∀g:ℝ,0<g→ε<width→(∀s,p (some i) s=g*(Real.exp (-s)-Real.exp (-(c (some i))))) →
    R.lo (some i)=g*(ε/4)→R.hi (some i)=g*(3*ε/4)→R.label a=some i→
    F.kind (some i)=(if κ=0 then .degenerate else .nondegenerate)→F.κ (some i)=κ→
    F.timeUnits (some i)=1→F.gapUnits (some i)=g→F.scale (some i)=ε→
    (∀y∈(θ (some i) j).source,
      let chart:OpenPartialHomeomorph (Y i) Ω:=θ (some i) j
      let z:=chart y
      let x:=mfderiv I₂ I₂ (chart:(Y i)→Ω) y
      F.Γ a (1,z)=X.Γ y ∧
      F.γ a (1,z)=c30rTod5LiteralAngularGramWrittenIn X.γ chart z ∧
      F.Y a (1,z)=x (X.Y y) ∧ F.W a (1,z)=x (X.W y))→
    ∀ (old:Bool×Q)(terminal:Aw)(v:Bool×Q)(x:ActualFillingDouble d),
      (e (some i) x.val.2.val).2∈U→x∈R.physicalRoom (.switch a v)→
      R.lo (some i)≤d x.val.2→d x.val.2≤R.hi (some i)→
      let y:=C.chart (.inr a) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift a (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr a) y) v v<0

theorem c30rTod5_the_same_actual_cap_switch_test_restricts_only_its_true_receiving_angle_and_its_unused_width
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i:Idx,OpenPartialHomeomorph Q (ℝ×Ang i))
    (θ:∀i:Idx,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (i:I)[ChartedSpace Ω (Y i)](j:Y i)(κ a b:ℝ)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(U V:Set (Y i))(UV:U⊆V)(ab:a≤b)
    (test:C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe e θ i j κ b X V):
    C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe e θ i j κ a X U:=by
  intro _ _ _ _ _ _ _ _ _ K d C ε dom rd inst g gp ht shape lo hi lab ty kap time gap scale fields
    old terminal v x own sw low high
  exact test _ _ _ _ _ _ _ _ _ dom rd inst g gp (ht.trans_le ab) shape lo hi lab ty kap time gap scale
    fields old terminal v x (UV own) sw low high

theorem c30rTod5_empty_receiving_rooms_have_no_physical_switch_events
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i:Idx,OpenPartialHomeomorph Q (ℝ×Ang i))
    (θ:∀i:Idx,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (i:I)[ChartedSpace Ω (Y i)](j:Y i)(κ w:ℝ)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)):
    C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe e θ i j κ w X ∅:=by
  intro _ _ _ _ _ _ _ _ _ K d C ε dom rd inst g gp ht shape lo hi lab ty kap time gap scale fields
    old terminal v x own
  exact own.elim

def C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (i:I) [ChartedSpace Ω (Y i)]
    (outer:OpenPartialHomeomorph Q (ℝ×Y i))(l κ:ℝ)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X)
    (angle:Y i→OpenPartialHomeomorph (Y i) Ω):Prop :=
  C30RTod5ActualOldInnerPhysicalTravel N outer l κ X phase ∧
  ∀(e:∀i:Idx,OpenPartialHomeomorph Q (ℝ×Ang i))
    (θ:∀i:Idx,Ang i→OpenPartialHomeomorph (Ang i) Ω),
    e (some i)=outer→θ (some i)=angle→
    ∃ (K:Y i→Set (Y i))(w:ℝ),
      0<w ∧ (∀y,∃j,y∈K j) ∧ (∀j,K j⊆(angle j).source) ∧ ∀j,
      C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe e θ i j κ w X (K j)

/-- At each actual angle first choose an open receiving room and a
width. Only then select a genuine finite cover of the compact
angular body and use one positive width for those original rooms. -/
theorem c30rTod5_finitely_many_true_receiving_rooms_share_one_positive_width_for_their_actual_active_switches
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (θ:C→OpenPartialHomeomorph C Ω)(Test:C→Set C→ℝ→Prop)
    (mono:∀j U V s t,U⊆V→s≤t→Test j V t→Test j U s)
    (empty:∀j s,Test j ∅ s)
    (localData:∀j,∃U:Set C,IsOpen U ∧ j∈U ∧ U⊆(θ j).source ∧ ∃w>0,Test j U w):
    ∃ (U:C→Set C)(w:ℝ),0<w ∧ (∀y,∃j,y∈U j) ∧ (∀j,U j⊆(θ j).source) ∧ ∀j,Test j (U j) w:=by
  classical
  choose U op own sub w wp native using localData
  obtain ⟨F,cov⟩:=isCompact_univ.elim_finite_subcover U op (fun y _=>mem_iUnion.mpr ⟨y,own y⟩)
  have width(s:Finset C):∃δ>0,∀j∈s,δ≤w j:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert j s hj ind=>
      obtain ⟨δ,dp,small⟩:=ind
      refine ⟨min δ (w j),lt_min dp (wp j),?_⟩
      intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (small _ hi)
  obtain ⟨δ,dp,small⟩:=width F
  let V (j:C):Set C:=if j∈F then U j else ∅
  refine ⟨V,δ,dp,?_,?_,?_⟩
  · intro y
    obtain ⟨j,hj,hy⟩:=mem_iUnion₂.mp (cov (mem_univ y))
    exact ⟨j,by simpa only [V,if_pos hj] using hy⟩
  · intro j;by_cases h:j∈F
    · simpa only [V,if_pos h] using sub j
    · simp only [V,if_neg h,empty_subset]
  · intro j;by_cases h:j∈F
    · simpa only [V,if_pos h] using mono j (U j) (U j) δ (w j) Subset.rfl (small j h) (native j)
    · simpa only [V,if_neg h] using empty j δ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_finitely_many_true_receiving_rooms_share_one_positive_width_for_their_actual_active_switches

#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_cap_switch_test_restricts_only_its_true_receiving_angle_and_its_unused_width
#print axioms EMClassification.Tod4.c30rTod5_empty_receiving_rooms_have_no_physical_switch_events
