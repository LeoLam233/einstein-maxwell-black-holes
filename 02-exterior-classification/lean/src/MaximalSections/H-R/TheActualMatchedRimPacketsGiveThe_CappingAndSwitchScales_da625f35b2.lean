import C30RTod5TheActualInnerAndOuterRimPacketsDetermineOneCanonicalHeterogeneousAngularAtlasOnTheirOwnLabelsR2
import C30RTod5TheGenuineCofinalFillingOfTheOriginalHeterogeneousRimsUsesItsEntireSignedGapAndExactThreePhysicalRatioThresholds
import C30RTod5TheTrueMatchedRimPacketsAndTheirActualHarmonicOuterEndSupplyAllOriginalSmoothCofinalCompactFillingDomainsR2

namespace EMClassification.Tod4
open Set Filter Function Topology 
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)



/-- At level n the integral boundary depth and all physical room
identifications are kept together. The atlas describes the same Q
and the actual angles, including the genuine harmonic outer sphere. -/
def C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales
    [Finite I] (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace; C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel):Prop :=
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    let e:=B.log
    let θ:=B.angle
    let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut e (c n)
    (∀n,∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→Q)) Q (Σ i,C30RTod5SharpRimAngle Y i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx),
      (∀i,C.start i≤b n i ∧ m i<b n i ∧ B.base i<b n i) ∧
      (∀i,v i≠0 ∧ (p i).source=Ioi (b n i) ∧
        ∀x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
          p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i))) ∧
      (∀ i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c n i)=0 ∧ φ i (b n i)=1 ∧
        (p i).source=Ioi (b n i) ∧ (∀ x,p i x=φ i x)) ∧
      (∀ i,
        let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
        let eps := c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
        R.lo i=g*(if c30rTod5IsOriginalAFLabel i then eps else eps/4) ∧
        R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*eps else 3*eps/4) ∧
        R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps)) ∧
      R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (e i).source) ∧
      (∀i q,q∈R.side i→X.radius q.val<R.hiOpen i→b n i<(e i q.val).1) ∧
      (∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val) ∧
      (∀p (q:K n),0<X.radius q.val→q.val∈(extChartAt CutModel p).source→q∈(A.core p).source) ∧
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) ∧
      (∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart e p θ j).target) ∧
      ∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) ∧
    ∀ S:Set Q,IsCompact S→∀ᶠ n in atTop,
      ∃ V:Set Q,IsOpen V ∧ S⊆V ∧ V⊆K n ∧ ∀q∈V,∀i,q∈(e i).source→(e i q).1<b n i

theorem c30rTod5_the_same_matched_AF_and_inner_rim_packets_produce_all_their_original_filling_domains_with_the_exact_signed_scaling
    [Finite I][∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C₀:ActualGraphNativeLogClockCollars Q Idx)
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C₀ (some i))
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (outer:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)(m:Idx→ℝ)
    (ot:outer.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere))
    (oroom:(C.room none:Set Q)=outer.source)(odepth:C.depth none=(fun q=>(outer q).1))
    (oSmooth:letI:=H.actualOrbitChartedSpace
      letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ outer outer.source ∧
        ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ outer.symm outer.target)
    (inner:∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.start (some i)=(U i).cut ∧
      C.depth (some i)=fun q=>((U i).chart q).1):
    letI:=H.actualOrbitChartedSpace
    ∃ (A:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SpaceModel),
      (A.log none).source=outer.source ∧ (∀q,A.log none q=((outer q).1,ULift.up (outer q).2)) ∧
      (∀i,A.log (some i)=(U i).chart) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C A m L:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  obtain ⟨_,_,product,productSmooth,_,_,_⟩:=H.actualSmoothAffineProduct
  have surj:Surjective (fun x:H.actualOutsideOpen=>(product x).2):=by
    intro z
    exact ⟨product.symm (0,z),congrArg Prod.snd (product.apply_symm_apply (0,z))⟩
  have pre:IsPreconnected (univ:Set Q):=by
    have h:=isPreconnected_univ.image (fun x:H.actualOutsideOpen=>(product x).2)
      (continuous_snd.comp productSmooth.continuous).continuousOn
    rw [image_univ,surj.range_eq] at h
    exact h
  letI:PreconnectedSpace Q:=⟨pre⟩
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i,ChartedSpace Ω (Y i):=fun i=>(U i).charted
  letI:∀i,IsManifold 𝓘(ℝ,Ω) ∞ (Y i):=fun i=>(U i).manifold
  obtain ⟨A,_,_,src,depth,inside⟩:=
    c30rTod5_the_actual_end_packets_supply_one_finite_cut_atlas_with_their_unchanged_log_depths_and_native_angles
      Y outer (Real.log B) ot oSmooth.1 oSmooth.2 (fun i=>(U i).chart) (fun i=>(U i).low)
      (fun i=>(U i).target) (fun i=>(U i).smooth.1) (fun i=>(U i).smooth.2)
  letI:=A.ch
  have room(i:Idx):(C.room i:Set Q)=(A.log i).source:=by
    cases i with
    | none=>exact oroom.trans src.symm
    | some i=>rw [inside i];exact (inner i).1
  have read(i:Idx):C.depth i=(fun q=>(A.log i q).1):=by
    cases i with
    | none=>
      funext q
      exact (congrFun odepth q).trans (congrArg Prod.fst (depth q)).symm
    | some i=>rw [inside i];exact (inner i).2.2
  let L:(ℝ×Ω)≃L[ℝ]SpaceModel:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [SpaceModel,Module.finrank_prod])
  obtain ⟨v,v₀⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel 0
  let y₀:ActualEndUnitSphere:=⟨‖v‖⁻¹ • v,by
    change dist (‖v‖⁻¹ • v) (0:SpaceModel)=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr v₀.le),inv_mul_cancel₀ v₀.ne']⟩
  refine ⟨A,L,src,depth,inside,?_⟩
  exact c30rTod5_one_genuine_cofinal_sequence_has_its_actual_full_signed_gap_and_exact_prescribed_physical_ratios
    C A.log A.base m A.target room read c30rTod5IsOriginalAFLabel A.angle
    (fun i y=>⟨y,A.angleCover i y⟩) A.logSmooth A.invSmooth A.angleSmooth A.angleInvSmooth
    L none (ULift.up y₀)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_matched_AF_and_inner_rim_packets_produce_all_their_original_filling_domains_with_the_exact_signed_scaling

