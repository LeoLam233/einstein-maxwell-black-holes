import C30RTod5TheOriginalActuallySolvedOldPhysicalOuterGraphIsUniformlyBoundedThroughItsTrueHarmonicAnnulusWithOneFixedOriginalCompactPriceR9
import C30RTod5TheOriginalMarkedOuterCapAndItsGenuineRegisteredAnglesPayTheExactPolarGramOfTheVerySameHarmonicCartesianCoordinatesR2
import C30RTod5TheOnePreciselyRegisteredCofinalMaximalHeightSequenceKeepsAllItsTrueCapAndSwitchFieldsWithUniformHeightsOnOriginalCompacts
import C30RTod5TheSameTrueCompactReferenceBoundForTheOriginalSolvedOldGraphReadsBothActualSignedPages

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap MeasureTheory
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Ω" => (ℝ×ℝ)
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "V₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 0 in
/-- The old normalized functions already chosen on the cofinal
physical doubles are uniformly bounded on their full moving native
harmonic annuli. This uses the same two pages, exact installed
Cartesian gauge, and the previously obtained compact causal bound. -/
theorem c30rTod5_the_same_selected_old_cofinal_height_is_uniform_in_its_original_harmonic_asymptotic_annuli
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (readAF:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (src:letI:=H.actualOrbitChartedSpace;(B.log none).source=eAF.source)
    (reader:letI:=H.actualOrbitChartedSpace;∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (κ:I→ℝ)(old:Bool×Q)(terminal:Aw)(q₀:Q)
    (calm:let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0)
    (m:ℕ)(f:ℕ→Q→ℝ):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
    letI:ChartedSpace V₂ (Ang none):=B.ch none
    let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
    ContMDiff (𝓘(ℝ,V₂)) (𝓡 2) ∞ lift→ContMDiff (𝓡 2) (𝓘(ℝ,V₂)) ∞ lift.symm→
    let b(n:ℕ)(j:Idx):ℝ:=max (Book.start j) (max (B.base j) (a j))+(n:ℝ)+1
    let c(n:ℕ)(j:Idx):ℝ:=b n j+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
    (Book.room none:Set Q)=(B.log none).source→
    Book.depth none=(fun q=>(B.log none q).1)→
    Pairwise (Disjoint on (fun j=>(B.log j).source))→
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
    (∀s y,G.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) y)→
    (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
      N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ (f n))→
    (∀T:Set Q,IsCompact T→∃B₀:ℝ,∀ᶠ n in atTop,∀q∈T,|f n q|≤B₀)→
    ∃r₀ H₀:ℝ,1<r₀ ∧ 0≤H₀ ∧
      ∀ᶠ n in atTop,∀q∈K n,q∈(B.log none).source→
        ‖k q‖∈Ioo r₀ (2*c30rTod5OriginalRatioScale true (c (n+m) none))→|f n q|≤H₀:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace V₂ (Ang none):=B.ch none
  intro lift lf li b c K room dep sep G gamma solved compact
  have reads(q:Q):(B.log none q).1=(eAF q).1 ∧ lift (B.log none q).2=(eAF q).2:=by
    rw [reader q]
    exact ⟨rfl,rfl⟩
  obtain ⟨r₀,Kstar,bound,br,KC,price⟩:=
    c30rTod5_the_original_actual_old_solution_is_uniformly_bounded_on_its_real_far_annuli_by_one_fixed_compact_original_height
      N Qe H.actualOutsideOrbitT2 k eAF r AF rp readAF Book B.log B.angle none lift src reads sep room dep
  obtain ⟨B₀,CB⟩:=compact Kstar KC
  let B₁:=max B₀ 1
  have BP:0<B₁:=zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨r₀,max 0 (bound B₁),br,le_max_left _ _,?_⟩
  have late (j:Idx)(A:ℝ):∀ᶠ n:ℕ in atTop,A<b (n+m) j:=by
    obtain ⟨t,ht⟩:=exists_nat_gt (A-max (Book.start j) (max (B.base j) (a j))-1)
    filter_upwards [eventually_ge_atTop t] with n hn
    have k:(t:ℝ)≤((n+m:ℕ):ℝ):=Nat.cast_le.mpr (hn.trans (Nat.le_add_right n m))
    dsimp only [b]
    linarith only [ht,k]
  have lateBase:∀ᶠ n:ℕ in atTop,∀j,(B.log j q₀).1<b (n+m) j:=
    Filter.eventually_all.mpr (fun j=>late j _)
  have cn (n:ℕ)(j:Idx):b (n+m) j<c (n+m) j:=by
    have h:0≤Real.log 8:=Real.log_nonneg (by norm_num)
    dsimp only [c]
    linarith only [h]
  filter_upwards [CB,lateBase] with n compactHeight atBaseDepth
  obtain ⟨φ,p,X,A,R,P,W,inK,shape,thresholds,calibrated,tag,side,dom,rd,rates,seed,model,hi,stays,raw,
    j,ij,F,u,zero,chart,native,metric,D',sameD,time,cross,lor,allSolved,paths,hf⟩:=solved n
  let d:=X.radius∘(Subtype.val:K n→Q)
  let D:=ActualFillingDouble d
  let C:=A.closedWrittenDoubleCover.repackNative L
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:CompactSpace (K n):=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp X.connectedCut
  letI:CompactSpace D:=actualFillingDouble_compact d A.dcont
  letI:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  letI:SecondCountableTopology D:=inferInstance
  letI:MeasurableSpace D:=borel D
  letI:BorelSpace D:=⟨rfl⟩
  letI:Nonempty D:=⟨actualFillingDoubleIncl d true ⟨q₀,inK⟩⟩
  let Z:=W.actualWholePhysicalFill old terminal
  let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j ij).ownSpatialAtlas
  letI:IsLocallyFiniteMeasure A'.volume:=A'.volume_locallyFinite
  letI:IsFiniteMeasure A'.volume:=⟨isCompact_univ.measure_lt_top⟩
  have cb:((⟨q₀,inK⟩:K n)∉R.baseClosed):=stays ⟨q₀,inK⟩ (fun j _=>atBaseDepth j)
  have basePos:0<X.radius q₀:=by
    refine lt_of_le_of_ne (X.rangeRadius q₀).1 (Ne.symm ?_)
    intro E
    obtain ⟨j,_,h⟩:=(X.zeroSection q₀ inK).mp E
    exact (ne_of_lt ((atBaseDepth j).trans (cn n j))) h
  have base:=raw ⟨q₀,inK⟩ cb true q₀ (mem_extChartAt_source q₀)
  have regular:∀x,ContMDiffOn CutModel CutModel ∞ (A'.chart x).symm (A'.chart x).target:=by
    intro x
    rw [chart x]
    exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩)
  have Lor (x:D)(y:SpaceModel)(hy:y∈(A'.chart x).target):∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a d,actualFillingPair4 (F.G 1 x y) a d=graphMinkowskiPair (E a) (E d) := by
    rw [←sameD x y]
    exact lor 1 x y hy
  have Reflect:= (c30rTod5_the_solved_old_height_on_its_actual_signed_cut_equals_its_own_reflected_height
    N Qe B.log (c (n+m)) φ X L A R P W model old terminal ⟨q₀,inK⟩ calm
    base.2.1 (base.2.2 0) A' F j u chart (native ⟨q₀,inK⟩ true basePos) metric zero Lor).2
  have Cheight:=c30rTod5_the_unchanged_original_height_bound_on_a_fixed_real_reference_set_is_the_same_bound_on_both_pages_of_its_actual_solved_double
    N Qe B.log (c (n+m)) φ X L A R P W model old terminal ⟨q₀,inK⟩ calm
    base.2.1 (base.2.2 0) A' F j u chart (native ⟨q₀,inK⟩ true basePos) metric zero Lor Kstar B₁
    (fun q hq=>by rw [←hf];exact (compactHeight q hq).trans (le_max_left _ _))
  let ε:=c30rTod5OriginalRatioScale true (c (n+m) none)
  let g:=P.gapUnits none
  have gp:0<g:=P.gapUnitsPos none
  have ⟨kind,_,scale,gap,clock⟩:=rates none
  change P.kind none=.asymptoticallyFlat at kind
  change P.scale none=ε at scale
  change g=(Real.exp (c (n+m) none)-Real.exp (b (n+m) none))⁻¹ at gap
  change P.timeUnits none=N.a at clock
  have pe:∀x,p none x=g*(Real.exp (c (n+m) none)-Real.exp x):=calibrated none
  have φe:∀x,φ none x=g*(Real.exp (c (n+m) none)-Real.exp x):=
    fun x=>((shape none).2.2.2.2.2 x).symm.trans (pe x)
  have lo:R.lo none=g*ε:=by
    have q:R.lo none=g*P.scale none:=(thresholds none).1
    rw [q,scale]
  have upper:R.hi none=2*g*ε:=by
    have q:R.hi none=g*(2*P.scale none):=(thresholds none).2
    rw [q,scale];ring
  have tiny:2*g*ε<1:=by
    have lk:Real.log (3:ℝ)<Real.log 8:=Real.log_lt_log (by norm_num) (by norm_num)
    have h:=Real.exp_lt_exp.mpr (show b (n+m) none+Real.log 3<c (n+m) none by dsimp only [c];linarith)
    rw [Real.exp_add,Real.exp_log (show 0<(3:ℝ) by norm_num)] at h
    have ee:Real.exp (c (n+m) none)=3*ε:=by change _=3*(Real.exp (c (n+m) none)/3);ring
    have den:0<Real.exp (c (n+m) none)-Real.exp (b (n+m) none):=
      sub_pos.mpr (Real.exp_lt_exp.mpr (cn n _))
    calc
      2*g*ε=2*ε/(Real.exp (c (n+m) none)-Real.exp (b (n+m) none)):=by rw [gap,div_eq_mul_inv];ring
      _<1:=(div_lt_one den).mpr (by rw [ee] at h ⊢;linarith)
  have rawPolar:=c30rTod5_the_original_outer_seed_supplies_its_true_polar_split_in_each_registered_angle_of_its_same_harmonic_chart
    B G lift lf li gamma
  have Ppolar : ∀j:Ang none,
      let n:=fun β:Ω=>(lift ((B.angle none j).symm β)).val
      ∀β∈(B.angle none j).target,DifferentiableAt ℝ n β ∧
        ∀r:ℝ,∀v w:ℝ×Ω,
          let E:=fderiv ℝ (fun z:ℝ×Ω=>z.1 • n z.2) (r,β)
          inner ℝ (E v) (E w)=v.1*w.1+r^2*P.γ ⟨none,j⟩ (1,β) v.2 w.2:=by
    intro j n β hb
    rw [(seed ⟨none,j⟩ (1,β)).2.1]
    exact rawPolar j β hb
  have volumeRead(x:D)(y:SpaceModel):A'.metric x y=
      actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j x) y):=rfl
  intro q qK qe qr
  have pqr:r₀<2*ε:=qr.1.trans qr.2
  have v:=price (c (n+m)) p φ X L A R W P dom rd (fun k=>congrFun model k) tag (side none)
    g gp pe φe (shape none).2.2.1 (shape none).2.1 pqr tiny lo upper kind clock rfl scale Ppolar
    old terminal ⟨q₀,inK⟩ j ij A' chart volumeRead F u zero Reflect metric regular B₁ BP Cheight
    ⟨q,qK⟩ qe qr true
  have hq:f n q=u (actualFillingDoubleIncl d true ⟨q,qK⟩):=by
    rw [hf]
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left qK]
  rw [hq]
  exact v.trans (le_max_right _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_old_cofinal_height_is_uniform_in_its_original_harmonic_asymptotic_annuli
