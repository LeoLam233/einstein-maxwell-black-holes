import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_COMPLETE_LIMIT_BRANCH
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_NO_SPACELIKE_CORNER_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Reduction of the no-imprisonment step to the two exact
ordinary-sheet contradictions and the actual spacelike corner
chart. The kernel consumes these remaining physical obligations
as explicit dependencies, not as new axioms. -/
theorem ClassificationInput.original_cut_no_compact_normalized_orbit_of_branch_exclusion
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (hCl : ∀ t > 0, (c t).1 ∈ closure (range H.cut.inclusion))
    (hExterior : ∀ t > 0, (c t).1 ∈ closure H.outside)
    (hF : ∀ (W : Set M), IsCompact W → W ⊆ sliceEdge (range H.cut.inclusion) →
      W ⊆ H.Hplus → ∀ d : ℝ → M × SpaceTimeModel, (∀ t, (d t).1 ∈ W) →
      (∀ t, (⟨d t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K) →
      (∀ t, H.OriginalNormalizedNullAt O d t) → False)
    (hB : ∀ (W : Set M), IsCompact W → W ⊆ sliceEdge (range H.cut.inclusion) →
      W ⊆ H.Hminus → ∀ d : ℝ → M × SpaceTimeModel, (∀ t, (d t).1 ∈ W) →
      (∀ t, (⟨d t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K) →
      (∀ t, H.OriginalNormalizedNullAt O d t) → False)
    (hCorner : ∀ d : ℝ → M × SpaceTimeModel, (∀ t, (d t).1 ∈ H.HplusClosed ∩ H.HminusClosed) →
      (∀ t, H.OriginalNormalizedNullAt O d t) →
      ∃ (ι : HorizonPhysicalScreen → M) (w : ℝ → HorizonPhysicalScreen),
        DifferentiableAt ℝ w 0 ∧
        MDifferentiableAt 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w 0) ∧
        (∀ v : TVec (ι (w 0)), v ∈ LinearMap.range
          (mfderiv 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w 0)).toLinearMap →
          v ≠ 0 → 0 < H.g (ι (w 0)) v v) ∧
        (Prod.fst ∘ d) =ᶠ[𝓝 0] (ι ∘ w)) : False := by
  obtain ⟨W,hW,hE,hCase,d,hd,hU,hN⟩ :=
    H.original_cut_complete_limit_ordinary_or_corner O K hK hV hT c h hOrbit hCl hExterior
  rcases hCase with h₁|h₂|h₃
  · exact hF W hW hE h₁ d hd hU hN
  · exact hB W hW hE h₂ d hd hU hN
  · obtain ⟨ι,w,hw,hι,hSpace,hEq⟩ := hCorner d (fun t => h₃ (hd t)) hN
    exact H.original_unit_null_phase_not_spacelike_corner O K d 0 (hN 0) (hU 0) ι w hw hι hSpace hEq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_no_compact_normalized_orbit_of_branch_exclusion
