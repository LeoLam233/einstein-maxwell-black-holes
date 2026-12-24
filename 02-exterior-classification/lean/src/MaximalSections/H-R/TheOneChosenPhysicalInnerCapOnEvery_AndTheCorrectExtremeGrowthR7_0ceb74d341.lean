import C30RTod5TheOnePreciselyRegisteredCofinalMaximalHeightSequenceKeepsAllItsTrueCapAndSwitchFieldsWithUniformHeightsOnOriginalCompacts
import C30RTod5OneActualFixedEarlyInnerReferenceSphereChoosesBothRoundedProfilesWithUniformLateCutHeightAndTruePowerWeightsR4
import C30RTod5TheSameTrueCompactReferenceBoundForTheOriginalSolvedOldGraphReadsBothActualSignedPages
import C30RTod5TheActualJoinedLevelOneEndPaysTheWholeOldHeightOfItsSameSolvedMaximalGraphFromOneRealReferenceSphereAndItsOneMatchedPhysicalProfileR5
import C30RSeatEndsTheSingleChosenPhysicalCapDirectlyPaysItsOldSolverAtEveryGenuineClosedOrRetainedPointOnAllLateIntegerCutsFromTheirOwnNativeRadialReadersR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ω" => (ℝ×ℝ)
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)

set_option maxHeartbeats 0 in
/-- The actual compact estimates of the one solved old sequence are
used only at a single fixed original reference sphere for each end.
The true signed comparison then gives a bounded positive-gravity
tail and the precise square-root growth on a zero-gravity tail,
uniformly up to the receding true physical caps. -/
theorem c30rTod5_each_same_actual_old_inner_height_has_a_fixed_reference_and_its_uniform_end_power_bound_on_the_whole_retained_cut
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:I→ℝ)(kp:∀i,0≤κ i)
    (old:Bool×Q)(terminal:Aw)(q₀:Q)
    (calm:let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0)
    (m:ℕ)(f:ℕ→Q→ℝ):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
    letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
    let b(n:ℕ)(j:Idx):ℝ:=max (Book.start j) (max (B.base j) (a j))+(n:ℝ)+1
    let c(n:ℕ)(j:Idx):ℝ:=b n j+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
    (∀j,(Book.room j:Set Q)=(B.log j).source)→
    (∀j,Book.depth j=fun q=>(B.log j q).1)→
    Pairwise (Disjoint on (fun j=>(B.log j).source))→
    ∀(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
    (∀i,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i))→
    (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
      G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
    (∀i,EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N Qe B i (κ i) 1 (1/2) (decide (κ i=0)) (X i) ∧
      EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N Qe B.log (some i) 1 (1/2) (decide (κ i=0)))→
    (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
      N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ (f n))→
    (∀T:Set Q,IsCompact T→∃A:ℝ,∀ᶠ n in atTop,∀q∈T,|f n q|≤A)→
    ∀i,∃s₀ B₀:ℝ,Book.start (some i)<s₀ ∧
      ∀ᶠ n in atTop,∀q∈K n,q∈(B.log (some i)).source→s₀≤(B.log (some i) q).1→
        |f n q|≤(if κ i=0 then B₀+17*(Real.exp (-(B.log (some i) q).1))^(-(1/2:ℝ))
        else B₀+5*(Real.exp (-s₀))^(1/2:ℝ)):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
  intro b c K room dep sep X G cancel fields physical solved compact i
  let ei:OpenPartialHomeomorph Q (ℝ×Y i):=B.log (some i)
  have deep:∀s>max (Book.start (some i)) (B.base (some i)),∀y:Y i,(s,y)∈ei.target:=by
    intro s h y
    rw [show ei.target=Ioi (B.base (some i))×ˢ(univ:Set (Y i)) from B.target (some i)]
    exact ⟨(le_max_right _ _).trans_lt h,mem_univ _⟩
  obtain ⟨rMax,rp,check⟩:=
    the_single_unchanged_and_installed_physical_inner_cap_pays_both_old_solver_curvatures_on_its_actual_glued_neck_at_every_sufficiently_late_original_integer_cut_with_only_the_raw_recorded_radius
      N Qe B i (κ i) X (physical i).1 (physical i).2
  obtain ⟨s₀,spos,rsmall,Kc,atRim,profiles⟩:=
    c30rTod5_one_fixed_original_reference_sphere_in_the_same_log_end_pays_both_rounded_power_profiles_for_all_later_cuts
      ei _ (κ i) rMax (kp i) rp deep
  let r₀:=Real.exp (-s₀)
  let K₀:=ei.symm '' ({s₀}×ˢ(univ:Set (Y i)))
  have rpos:0<r₀:=Real.exp_pos _
  obtain ⟨n₀,all⟩:=check r₀ ⟨rpos,rsmall.le⟩ (fun j=>max (Book.start j) (max (B.base j) (a j)))
  obtain ⟨B₀,h₀⟩:=compact K₀ Kc
  refine ⟨s₀,B₀,(le_max_left _ _).trans_lt spos,?_⟩
  have late (j:Idx)(A:ℝ):∀ᶠ n:ℕ in atTop,A<b (n+m) j:=by
    obtain ⟨k,hk⟩:=exists_nat_gt (A-max (Book.start j) (max (B.base j) (a j))-1)
    filter_upwards [eventually_ge_atTop k] with n hn
    have o:(k:ℝ)≤((n+m:ℕ):ℝ):=Nat.cast_le.mpr (hn.trans (Nat.le_add_right n m))
    dsimp only [b]
    linarith only [hk,o]
  have lateBase:∀ᶠ n:ℕ in atTop,∀j,(B.log j q₀).1<b (n+m) j:=
    Filter.eventually_all.mpr (fun j=>late j _)
  have cn (n:ℕ)(j:Idx):b (n+m) j<c (n+m) j:=by
    have h:0≤Real.log 8:=Real.log_nonneg (by norm_num)
    dsimp only [c]
    linarith only [h]
  filter_upwards [h₀,lateBase,late (some i) (s₀+Real.log 4),eventually_ge_atTop n₀]
    with n smallRim allBase bc cofinal
  have early:Book.start (some i)≤s₀:=(le_max_left _ _).trans spos.le
  have bs:s₀<b (n+m) (some i):=
    (le_add_of_nonneg_right (Real.log_nonneg (by norm_num))).trans_lt bc
  have strictCut:s₀<c (n+m) (some i):=bs.trans (cn n _)
  have cc:s₀+Real.log 4<c (n+m) (some i):=bc.trans (cn n _)
  obtain ⟨uFlux,h,hSmooth,even,hread,level,estimate,flux⟩:=profiles (c (n+m) (some i)) B₀ cc
  obtain ⟨φ,p,rad,A,R,P,W,inK,shape,thresholds,calibrated,tag,side,dom,rd,rates,seed,model,hi,stays,raw,
    j,ij,F,u,zero,chart,native,metric,D',sameD,time,cross,lor,allSolved,paths,exactF⟩:=solved n
  let d:=rad.radius∘(Subtype.val:K n→Q)
  let D:=ActualFillingDouble d
  let C:=A.closedWrittenDoubleCover.repackNative L
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  let base:=actualFillingDoubleIncl d true ⟨q₀,inK⟩
  obtain ⟨kind,grav,scale,gap,clock⟩:=rates (some i)
  simp only [Option.elim_some] at kind grav
  change P.scale (some i)=c30rTod5OriginalRatioScale false (c (n+m) (some i)) at scale
  change P.timeUnits (some i)=1 at clock
  have scale' : P.scale (some i)=4*Real.exp (-(c (n+m) (some i))):=scale
  have kind' : P.kind (some i)=if decide (κ i=0) then .degenerate else .nondegenerate:=by
    by_cases z:κ i=0 <;> simpa [z] using kind
  obtain ⟨lo,upper⟩:=thresholds (some i)
  change R.lo (some i)=P.gapUnits (some i)*(P.scale (some i)/4) at lo
  change R.hi (some i)=P.gapUnits (some i)*(3*P.scale (some i)/4) at upper
  have pwrite:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (n+m) (some i)))):=
    calibrated (some i)
  have hread' : EqOn h (fun s:ℝ=>
      if κ i=0 then B₀+((4*Real.exp (-(c (n+m) (some i)))/4+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ)))
      else B₀+(r₀^(1/2:ℝ)-(4*Real.exp (-(c (n+m) (some i)))/4+s)^(1/2:ℝ)))
      (Ioo (3*(4*Real.exp (-(c (n+m) (some i))))/16) (2*r₀)):=by
    by_cases z:κ i=0 <;> simpa only [z,if_true,if_false] using hread
  have nonPure:=all (n+m) (cofinal.trans (Nat.le_add_right n m)) (b (n+m)) (c (n+m))
    (fun _=>rfl) (fun _=>rfl) p rad L A dom rd R tag P W (fun j=>congrFun model j)
    scale kind' grav clock (P.gapUnits (some i)) pwrite (shape (some i)).2.2.2.2.2
    (shape (some i)).2.2.2.1 (by exact gap)
    (by rw [lo,scale]; ring) (by rw [upper,scale]; ring)
    G fields seed (side (some i)) old terminal h B₀ (by simpa only [neg_mul,r₀] using hSmooth) hread'
  have baseKeep:((⟨q₀,inK⟩:K n)∉R.baseClosed):=
    stays ⟨q₀,inK⟩ (fun j _=>allBase j)
  have basePos:0<rad.radius q₀:=by
    refine lt_of_le_of_ne (rad.rangeRadius q₀).1 (Ne.symm ?_)
    intro E
    obtain ⟨j,_,h⟩:=(rad.zeroSection q₀ inK).mp E
    exact (ne_of_lt ((allBase j).trans (cn n j))) h
  have atBase:=raw ⟨q₀,inK⟩ baseKeep true q₀ (mem_extChartAt_source q₀)
  let Z:=W.actualWholePhysicalFill old terminal
  let A':= ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j ij).ownSpatialAtlas
  have regular:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart x).symm (A'.chart x).target:=by
    intro x
    rw [chart x]
    exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩)
  have Lor (x:D)(y:SpaceModel)(yr:y∈(A'.chart x).target):∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (E a) (E b) := by
    rw [←sameD x y]
    exact lor 1 x y yr
  have rim:=c30rTod5_the_unchanged_original_height_bound_on_a_fixed_real_reference_set_is_the_same_bound_on_both_pages_of_its_actual_solved_double
    N Qe B.log (c (n+m)) φ rad L A R P W model old terminal ⟨q₀,inK⟩ calm
    atBase.2.1 (atBase.2.2 0) _ F j u chart (native ⟨q₀,inK⟩ true basePos) metric zero Lor K₀ B₀
    (fun q hq=>by rw [←exactF]; exact smallRim q hq)
  have flux' (r:ℝ)(rt:r∈Ioo (-(2*r₀)) (2*r₀)):=
    show 0<c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r ∧
      (if P.kind (some i)=.nondegenerate then
        0<1-(P.κ (some i)*c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^2*(deriv h r)^2 ∧
        (P.κ (some i)*c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^2*deriv h r/
          Real.sqrt (1-(P.κ (some i)*c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^2*(deriv h r)^2)=uFlux r
      else 0<1-(c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^4*(deriv h r)^2 ∧
        (c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^3*deriv h r/
          Real.sqrt (1-(c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r)^4*(deriv h r)^2)=uFlux r) ∧ deriv uFlux r<0 from by
    rw [scale',kind,grav]
    by_cases w:κ i=0 <;> simpa [w] using flux r rt
  let bound:=fun r:ℝ=>if κ i=0 then B₀+17*r^(-(1/2:ℝ)) else B₀+5*r₀^(1/2:ℝ)
  have small₀:Real.exp (-(b (n+m) (some i)))<2*r₀:=
    (show Real.exp (-(b (n+m) (some i)))<r₀ from Real.exp_lt_exp.mpr (neg_lt_neg bs)).trans (by linarith only [rpos])
  have nAF:P.kind (some i)≠.asymptoticallyFlat:=by by_cases o:κ i=0 <;> simp [kind,o]
  have main:=c30rTod5_the_same_actual_old_height_is_bounded_by_its_literal_rounded_profile_on_the_entire_joined_end_once_the_one_true_reference_rim_has_been_bounded
    N Qe B Book room dep sep (c (n+m)) (b (n+m)) p φ rad L A R P W dom rd side tag (fun j=>congrFun model j)
    old terminal i s₀ early strictCut nAF clock (2*r₀) B₀ h uFlux bound hSmooth even small₀
    (by change r₀<2*r₀; linarith only [rpos]) level estimate (shape (some i)).2.2.2.2.1 (shape (some i)).2.2.2.2.2 pwrite
    G X cancel fields seed flux' (fun x hx rs lx j src=>nonPure x hx (by simpa only [r₀,Real.log_exp,neg_neg] using rs) lx j src)
    _ F base u zero regular j chart metric (fun x hx eq=>rim x (atRim x.val.2.val hx.1 eq))
  intro q qK qE far
  have fRead:f n q=u (actualFillingDoubleIncl d true ⟨q,qK⟩):=by
    rw [exactF]
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left qK]
  rw [fRead]
  exact (main (actualFillingDoubleIncl d true ⟨q,qK⟩) ⟨qE,far⟩).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_same_actual_old_inner_height_has_a_fixed_reference_and_its_uniform_end_power_bound_on_the_whole_retained_cut
