import C30RTod6TheSameRetainedExtremePowerFrameWorksWithTheOriginalFiniteEnumerationOfItsInstalledOldCutoff
import C30RTod6TheOriginalUnitParameterOldCapSuppliesEverySubcriticalPowerOnItsTwoRealClosedShouldersWithoutAnyDeformedFieldInput
import C30RTod5TheOneChosenPhysicalInnerCapOnEveryLateSolvedOldDoublePaysOneUniformRetainedHeightBoundAndTheCorrectExtremeGrowthR7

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
local instance c30rTod6ActualUnitOldSolverEveryChosenPowerOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod6NativeOriginalUnitHeightEveryRealPowerEdgeCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod6NativeOriginalUnitHeightEveryRealPowerEdgeCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang

set_option maxHeartbeats 0 in
/-- Each prescribed power holds on this chosen old solution, along the very
subsequence from which its unit Jacobi field was constructed. -/
theorem c30rTod6_each_original_old_maximal_height_and_its_same_uncut_limit_own_every_subcritical_extreme_power
    [Fintype Ix][∀i:Ix,CompactSpace (EndY i)]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (C₀:ActualGraphNativeLogClockCollars Q Idx)(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:Ix→ℝ)
    (old:Bool×Q)(terminal:Aw)(q₀:Q)
    (calm:let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0)
    (m:ℕ)(f:ℕ→Q→ℝ)(sub:ℕ→ℕ)(w:Q→ℝ)
    (incr:StrictMono sub)(point:∀q,Tendsto (fun n=>f (sub n) q) atTop (𝓝 (w q)))
    (i:Ix)(zi:κ i=0)(ref:PhysicalReferenceForOneOriginalMark R₀ i)
    (man:letI:ChartedSpace Ω ↥i.val:=B.ch (some i); IsManifold PC ∞ ↥i.val):
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
    letI(j:Ix):ChartedSpace Ω (EndY j):=B.ch (some j)
    letI:IsManifold PC ∞ ↥i.val:=man
    let b(n:ℕ)(j:Idx):ℝ:=max (C₀.start j) (max (B.base j) (a j))+(n:ℝ)+1
    let c(n:ℕ)(j:Idx):ℝ:=b n j+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
    ∀(X:∀j:Ix,C30RTod5FixedNativePhysicalTerminalCapAngles (EndY j))
     (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
     (tre:∀j:Idx,Ang j→ℝ×ℝ×ℝ)
     (h:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=↥i.val) N Qe (B.log (some i)) ref.P (a (some i)))
     (phys:C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R₀ i ref (B.log (some i)) (a (some i)) h (X i) (tre (some i))),
    (∀j,(C₀.room j:Set Q)=(B.log j).source)→
    (∀j,C₀.depth j=fun q=>(B.log j q).1)→Pairwise (Disjoint on (fun j=>(B.log j).source))→
    (∀j,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X j))→
    (∀j:Ix,∀s y,G.Γ (some j) s y=(X j).Γ y ∧ G.γ (some j) s y=(X j).γ y ∧
       G.Yfield (some j) s y=(X j).Y y ∧ G.Wfield (some j) s y=(X j).W y)→
    (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
       N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ (f n))→
    (∀T:Set Q,IsCompact T→∃A:ℝ,∀ᶠ n in atTop,∀q∈T,|f n q|≤A)→
    ∀β∈Ioo (0:ℝ) 1,∃s₀ D:ℝ, a (some i)<s₀ ∧ 0≤D ∧
    (∀ᶠ n in atTop,∀q∈K n,q∈(B.log (some i)).source→s₀≤(B.log (some i) q).1→
      |f n q|≤D+(1+32*β)*(Real.exp (-(B.log (some i) q).1))^(-β)) ∧
    ∀q∈(B.log (some i)).source,s₀≤(B.log (some i) q).1→
      |w q|≤D+(1+32*β)*(Real.exp (-(B.log (some i) q).1))^(-β):=by
  classical
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:Ix):ChartedSpace Ω (EndY j):=B.ch (some j)
  letI:IsManifold PC ∞ ↥i.val:=man
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  letI:T2Space Q:=H.actualOutsideOrbitT2
  intro b c K X G tre h phys room dep sep cancel fields solved compact β hβ
  obtain ⟨ηC,ηCp,closed⟩:=
    c30rTod6_the_same_original_singleton_cap_of_the_old_solved_sequence_supplies_both_closed_shoulders_at_every_prescribed_subcritical_power
       R₀ N Qe B i ref (a (some i)) β hβ.1 hβ.2 man G tre (X i) h phys (fields i 1)
  obtain ⟨ηR,ηRp,keep⟩:=
    c30rTod6_the_same_measured_retained_extreme_power_frame_uses_the_actual_enumeration_of_its_one_native_original_cutoff_without_a_new_filling (fo:=Fintype.ofFinite Idx)
       R₀ N Qe B i ref (a (some i)) β hβ.1 hβ.2 man (tre (some i)) (X i) h phys
  let ei:=B.log (some i)
  let start:=max (B.base (some i)) (a (some i))
  have tail(t:ℝ)(p:start<t)(y:↥i.val):(t,y)∈ei.target:=by
    rw [show ei.target=Ioi (B.base (some i))×ˢ(univ:Set ↥i.val) from B.target (some i)]
    exact ⟨(le_max_left _ _).trans_lt p,mem_univ _⟩
  obtain ⟨s₀,early,small,rimC,rimRead,pay⟩:=
    c30rTod6_the_two_actual_extreme_shoulders_and_retained_pages_control_every_existing_root_of_the_same_filling_at_its_chosen_original_subcritical_power
       (J:=Ang) N Qe C₀ B.log room dep sep (some i) (min ηC ηR) start (lt_min ηCp ηRp) β hβ.1 hβ.2 tail
  let K₀:=ei.symm '' ({s₀}×ˢ(univ:Set ↥i.val))
  obtain ⟨B₀,h₀⟩:=compact K₀ rimC
  let bound:=max 0 B₀
  have late (j:Idx)(A:ℝ):∀ᶠ n:ℕ in atTop,A<b (n+m) j:=by
    obtain ⟨k,hk⟩:=exists_nat_gt (A-max (C₀.start j) (max (B.base j) (a j))-1)
    filter_upwards [eventually_ge_atTop k] with n hn
    have o:(k:ℝ)≤((n+m:ℕ):ℝ):=Nat.cast_le.mpr (hn.trans (Nat.le_add_right n m))
    dsimp only [b]
    linarith only [hk,o]
  have lateBase(q:Q):∀ᶠ n:ℕ in atTop,∀j,(B.log j q).1<b (n+m) j:=
    Filter.eventually_all.mpr (fun j=>late j _)
  have cn (n:ℕ)(j:Idx):b (n+m) j<c (n+m) j:=by
    have g:0≤Real.log 8:=Real.log_nonneg (by norm_num)
    dsimp only [c];linarith only [g]
  have estimate:∀ᶠ n in atTop,∀q∈K n,q∈ei.source→s₀≤(ei q).1→
      |f n q|≤bound+(1+32*β)*(Real.exp (-(ei q).1))^(-β):=by
    filter_upwards [h₀,lateBase q₀,late (some i) (s₀+Real.log 4)] with n smallRim allBase bc
    have bs:s₀<b (n+m) (some i):=
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num))).trans_lt bc
    have cc:s₀+Real.log 4<c (n+m) (some i):=bc.trans (cn n _)
    obtain ⟨φ,p,rad,A,R,P,W,inK,shape,thresholds,calibrated,tag,side,dom,rd,rates,seed,model,hi,stays,raw,
      j,ij,F,u,zero,chart,native,metric,D',sameD,time,cross,lor,allSolved,paths,exactF⟩:=solved n
    let d:=rad.radius∘(Subtype.val:K n→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
    letI:CompactSpace (K n):=isCompact_iff_compactSpace.mp rad.compactCut
    letI:ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp rad.connectedCut
    letI:ConnectedSpace D:=actualFillingDouble_connected d A.dcont rad.nonemptyRim
    letI:T2Space D:=inferInstanceAs (T2Space (ActualFillingDouble d))
    let base:=actualFillingDoubleIncl d true ⟨q₀,inK⟩
    obtain ⟨kind,grav,scale,gap,clock⟩:=rates (some i)
    have knd:P.kind (some i)=.degenerate:=by simpa only [Option.elim_some,zi,if_true] using kind
    change P.scale (some i)=c30rTod5OriginalRatioScale false (c (n+m) (some i)) at scale
    change P.timeUnits (some i)=1 at clock
    have scale' : P.scale (some i)=4*Real.exp (-(c (n+m) (some i))):=scale
    obtain ⟨lo,upper⟩:=thresholds (some i)
    change R.lo (some i)=P.gapUnits (some i)*(P.scale (some i)/4) at lo
    change R.hi (some i)=P.gapUnits (some i)*(3*P.scale (some i)/4) at upper
    have lo':R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (n+m) (some i))/4:=by rw [lo,scale];ring
    have hi':R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (n+m) (some i))/4:=by rw [upper,scale];ring
    have pwrite:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (n+m) (some i)))):=calibrated (some i)
    have phwrite:∀s,φ (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (n+m) (some i)))):=
      fun s=>((shape (some i)).2.2.2.2.2 s).symm.trans (pwrite s)
    have smallC:c30rTod5OriginalRatioScale false (c (n+m) (some i))<ηC:=by
      change 4*Real.exp (-(c (n+m) (some i)))<ηC
      rw [show (4:ℝ)*Real.exp (-(c (n+m) (some i)))=Real.exp (Real.log 4-c (n+m) (some i)) by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]]
      exact (Real.exp_lt_exp.mpr (by linarith only [cc] : Real.log 4-c (n+m) (some i)< -s₀)).trans (small.trans_le (min_le_left _ _))
    have angular(y:EndY i):=c30rTod5_the_same_native_terminal_angular_target_pays_both_actual_installed_cap_divergences_without_an_overlap_assumption
      B (c (n+m)) p d L A R P dom rd G X cancel fields seed i y
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈ei.source ∧ s₀≤(ei x.val.2.val).1}
    have main:=pay (c (n+m)) (b (n+m)) p B.angle φ rad L A R ({(1:ℝ)}:Set ℝ) P W 1 (by simp) cc bs.le dom rd
      (side (some i)) tag phwrite (shape (some i)).2.2.2.2.1 pwrite (fun j=>congrFun model j) knd clock scale' lo' angular old terminal
    have closedP(x:D)(hx:x∈interior D₀)(y:EndY i)(q:Bool×Q)(src:x∈R.physicalRoom (.switch ⟨some i,y⟩ q))
       (rl:R.lo (some i)≤d x.val.2)(rh:d x.val.2≤R.hi (some i)):=
      closed (c (n+m)) p φ rad L A R P W dom rd tag pwrite (fun j=>congrFun model j) knd clock scale lo' hi' seed old terminal x y q src rl rh smallC
    have keepP(x:D)(hx:x∈interior D₀)(beyond:R.hi (some i)<d x.val.2):C30RTod6ActualExtremeNonpureEndPowerFrameAt β (X:=rad) W old terminal (some i) 1 x:=by
      have xd:x∈D₀:=interior_subset hx
      have sideP:x.val.2∈R.side (some i):=by rw [side];exact xd.1
      exact keep (c (n+m)) φ rad L A R ({(1:ℝ)}:Set ℝ) W 1 (by simp) ⟨zero_le_one,le_rfl⟩ old terminal x xd.1 sideP beyond
        ((Real.exp_le_exp.mpr (neg_le_neg xd.2)).trans_lt (small.trans_le (min_le_right _ _)))

    have baseKeep:((⟨q₀,inK⟩:K n)∉R.baseClosed):=stays ⟨q₀,inK⟩ (fun j _=>allBase j)
    have basePos:0<rad.radius q₀:=by
      refine lt_of_le_of_ne (rad.rangeRadius q₀).1 (Ne.symm ?_)
      intro radiusIsZero
      obtain ⟨j,_,h⟩:=(rad.zeroSection q₀ inK).mp radiusIsZero
      exact (ne_of_lt ((allBase j).trans (cn n j))) h
    have atBase:=raw ⟨q₀,inK⟩ baseKeep true q₀ (mem_extChartAt_source q₀)
    let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j ij).ownSpatialAtlas
    have regular:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart x).symm (A'.chart x).target:=by
      intro x
      rw [chart x]
      exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩)
    have Lor (x:D)(y:SpaceModel)(yr:y∈(A'.chart x).target):∃ V:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀α β,actualFillingPair4 (F.G 1 x y) α β=graphMinkowskiPair (V α) (V β) := by
      rw [←sameD x y];exact lor 1 x y yr
    have rim:=c30rTod5_the_unchanged_original_height_bound_on_a_fixed_real_reference_set_is_the_same_bound_on_both_pages_of_its_actual_solved_double
      N Qe B.log (c (n+m)) φ rad L A R P W model old terminal ⟨q₀,inK⟩ calm
      atBase.2.1 (atBase.2.2 0) _ F j u chart (native ⟨q₀,inK⟩ true basePos) metric zero Lor K₀ bound
      (fun q hq=>by rw [←exactF];exact (smallRim q hq).trans (le_max_right _ _))
    have endP:=main closedP keepP A' F base u zero regular j chart metric bound
      (fun x hx eq=>rim x (rimRead _ hx.1 eq))
    intro q qK qE far
    have fRead:f n q=u (actualFillingDoubleIncl d true ⟨q,qK⟩):=by
      rw [exactF];unfold c30rTod5PositiveFillingHeightOnOriginalBase;rw [dite_eq_left qK]
    rw [fRead]
    exact endP (actualFillingDoubleIncl d true ⟨q,qK⟩) ⟨qE,far⟩
  refine ⟨s₀,bound,(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt early),le_max_left _ _,estimate,?_⟩
  intro q qs qd
  have included:∀ᶠn in atTop,q∈K n:=by
    filter_upwards [lateBase q] with n hn
    intro outside
    obtain ⟨j,here,tooDeep⟩:=mem_iUnion.mp outside
    exact (not_lt_of_ge ((hn j).trans (cn n j)).le) tooDeep
  exact le_of_tendsto (point q).abs (incr.tendsto_atTop.eventually
    ((estimate.and included).mono (fun n hn=>hn.1 q hn.2 qs qd)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_each_original_old_maximal_height_and_its_same_uncut_limit_own_every_subcritical_extreme_power
