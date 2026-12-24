import C30RTod5EveryFixedCompactOriginalCausalFootprintStaysInTheUnchangedSideOfAnyActualLaterPhysicalFilling
import C30RTod5OneFixedActualHarmonicRimAndItsOriginalCausalWindowStayInsideEveryLaterChosenPhysicalDoubleR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Aw" => (Σ i:Idx,Ang i)

/-- An arbitrary fixed compact set, not just the early reference
cut for the finite double, gets its own two-way causal time window
from the same original orbit. Its full original physical tube is
retained on every late genuine filling: no time cost in the
artificial outer or inner joins enters these endpoint times. -/
theorem c30rTod5_every_original_compact_gets_its_causal_window_with_the_same_normalization_orbit_and_the_literal_retainment_in_all_later_fills
    (N:RestActualOriginalPhysicalEndReceipt H τ)(z:H.FarLabel)
    (zD:H.selectedEnd.ι z.val∈H.outside)
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L)
    (S:Set Q)(SC:IsCompact S):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    let e:=B.log
    let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut e (c n)
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
    ∃ window:C30RTod5FixedOriginalCausalWindow H z.val (c30rTod5FixedOriginalZeroCore N S),
      ∀ᶠ n in atTop,∃ (O:Set Q)(Ho:O⊆K n),
        IsOpen O ∧ S⊆O ∧ q₀∈O ∧
        (∀x (h:x∈window.tube),H.actualOrbitProjection ⟨x,window.exterior h⟩∈O) ∧
        ∀ (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e (c n) φ)
          (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→Q)) Q Aw Ω)
          (R:C30RTod5ActualSameTruncationShellRoster A L Idx),
          (∀i,StrictAnti (φ i) ∧ φ i (b n i)=1) →
          (∀i,R.side i=Subtype.val ⁻¹' (e i).source) →
          (∀i,
            let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
            let ε := c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
            R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*ε/2 else ε)) →
          ∀q (h:q∈O),(⟨q,Ho h⟩:K n)∉R.baseClosed:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  intro e b c K q₀
  obtain ⟨window⟩:=c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs N S SC z.val z.property
  letI:CompactSpace window.tube:=isCompact_iff_compactSpace.mp window.compact
  let lift:window.tube→H.actualOutsideOpen:=fun x=>⟨x.val,window.exterior x.property⟩
  have lc:Continuous lift:=continuous_subtype_val.subtype_mk (fun x=>window.exterior x.property)
  let T:=H.actualOrbitProjection∘lift
  have tc:Continuous T:=H.actualOrbitProjection_smooth.continuous.comp lc
  let A:=S∪({q₀}:Set Q)∪range T
  have Ac:IsCompact A:=(SC.union isCompact_singleton).union (isCompact_range tc)
  refine ⟨window,?_⟩
  filter_upwards [c30rTod5_any_true_fixed_compact_causal_footprint_lies_wholly_inside_every_later_same_physical_unchanged_filling C B m L domains A Ac] with n hi
  obtain ⟨O,Ho,Oo,AO,keep⟩:=hi
  exact ⟨O,Ho,Oo,fun y h=>AO (Or.inl (Or.inl h)),AO (Or.inl (Or.inr (mem_singleton q₀))),
    fun x h=>AO (Or.inr ⟨⟨x,h⟩,rfl⟩),keep⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_original_compact_gets_its_causal_window_with_the_same_normalization_orbit_and_the_literal_retainment_in_all_later_fills
