import C30RTod5EveryLateTrueHarmonicOuterRimContainsOneActualOriginalTimelikeReferenceOrbitOnItsOwnClosedCutR2
import C30RTod5EveryFixedCompactOriginalCausalFootprintStaysInTheUnchangedSideOfAnyActualLaterPhysicalFilling
import C30RTod5TheSameOriginalCausalWindowBoundsEveryCofinalOldHeightOnlyOnItsLiteralCoreR4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} [Finite I] {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Ix" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)

/-- One fixed genuine reference orbit and its original compact two-way
window work in every sufficiently late physical filling. The earlier
reference cut is itself a member of the exact same cofinal roster,
so its whole compact complement and every angular rim are genuine. -/
theorem c30rTod5_the_same_one_early_physical_causal_core_can_enclose_every_preassigned_original_compact_before_all_late_fills
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars Q Ix)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀ (a:Ix→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF r)
    (depth:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (outer:(B.log none).source=eAF.source)(outerRead:∀q,(B.log none q).1=(eAF q).1)
    (apart:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (floor:Ix→ℝ)(y:ActualEndUnitSphere)(K₀:Set Q)(K₀c:IsCompact K₀),
    let b:ℕ→Ix→ℝ:=fun n i=>max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
    let c:ℕ→Ix→ℝ:=fun n i=>b n i+1+Real.log 8+1
    ∃ (n₀:ℕ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
      let h:=c n₀
      let U:=c30rTod5SameOriginalCut B.log h
      let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
      let x:=(N.product (0,q)).val
      (∀i,max (B.base i) (floor i)<h i) ∧ IsCompact U ∧ K₀⊆U ∧ q∈U ∧
      q∈(B.log none).source ∧ (B.log none q).1=h none ∧ H.g x (H.T x) (H.T x)<0 ∧
      ∃ window:C30RTod5FixedOriginalCausalWindow H z.val (c30rTod5FixedOriginalZeroCore N U),
        ∀ᶠ n in atTop,
          (∀i,h i≤b n i) ∧ ∃ V:Set Q,IsOpen V ∧ U⊆V ∧ q∈V ∧
            V⊆c30rTod5SameOriginalCut B.log (c n) ∧
            (∀ w∈V,∀i,w∈(B.log i).source→(B.log i w).1<b n i) ∧
            ∀ w (ww:w∈window.tube),H.actualOrbitProjection ⟨w,window.exterior ww⟩∈V:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Finite Ix:=inferInstance
  letI:Fintype Ix:=Fintype.ofFinite Ix
  intro a L domains k eAF r AF depth outer outerRead apart floor y K₀ K₀c b c
  obtain ⟨minAF,_,find⟩:=c30rTod5_the_same_harmonic_outer_rim_locates_a_real_retained_timelike_origin_before_choosing_the_filling
    adm N k eAF r (floor none) AF depth B.log none outer outerRead apart
  have late:(∀ᶠ n:ℕ in atTop,∀ i:Ix,max (max (B.base i) (floor i)) minAF<c n i):=by
    rw [eventually_all]
    intro i
    obtain ⟨n,Nn⟩:=exists_nat_gt (max (max (B.base i) (floor i)) minAF
      - max (C.start i) (max (B.base i) (a i)) - (3+Real.log 8))
    filter_upwards [eventually_ge_atTop n] with j hj
    have hg:(n:ℝ)≤j:=by exact_mod_cast hj
    dsimp only [c,b]
    linarith only [Nn,hg]
  obtain ⟨n₀,nn,V₀,_,K₀V₀,V₀K₀,_⟩:=(late.and (domains.2 K₀ K₀c)).exists
  let h:=c n₀
  let U:=c30rTod5SameOriginalCut B.log h
  obtain ⟨z,zD,_,zs,zv,Uq,calm⟩:=find h ((le_max_right _ _).trans_lt (nn none)) y
  obtain ⟨φ,p,v,X,A,R,prices⟩:=domains.1 n₀
  have UC:IsCompact U:=X.compactCut
  let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  have good:∀i,max (B.base i) (floor i)<h i:=fun i=>(le_max_left _ _).trans_lt (nn i)
  obtain ⟨window⟩:=c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs N U UC z.val z.property
  letI:CompactSpace window.tube:=isCompact_iff_compactSpace.mp window.compact
  let t : window.tube→H.actualOutsideOpen := fun x=>⟨x.val,window.exterior x.property⟩
  have tC:Continuous t:=continuous_subtype_val.subtype_mk (fun x=>window.exterior x.property)
  have fC:Continuous (H.actualOrbitProjection∘t):=H.actualOrbitProjection_smooth.continuous.comp tC
  let E:=U∪({q}:Set Q)∪range (H.actualOrbitProjection∘t)
  have EC:IsCompact E:=(UC.union isCompact_singleton).union (isCompact_range fC)
  have future:(∀ᶠ n:ℕ in atTop,∀i:Ix,h i≤b n i):=by
    rw [eventually_all]
    intro i
    obtain ⟨u,Uu⟩:=exists_nat_gt (h i-max (C.start i) (max (B.base i) (a i))-1)
    filter_upwards [eventually_ge_atTop u] with n nu
    have q:(u:ℝ)≤n:=by exact_mod_cast nu
    dsimp only [b]
    linarith only [q,Uu]
  refine ⟨n₀,z,zD,good,UC,K₀V₀.trans V₀K₀,Uq,zs,zv,calm,window,?_⟩
  filter_upwards [future,domains.2 E EC] with n H ⟨V,VO,EV,VK,VB⟩
  exact ⟨H,V,VO,fun x X=>EV (Or.inl (Or.inl X)),EV (Or.inl (Or.inr (mem_singleton q))),
    VK,VB,fun x X=>EV (Or.inr ⟨⟨x,X⟩,rfl⟩)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_one_early_physical_causal_core_can_enclose_every_preassigned_original_compact_before_all_late_fills

