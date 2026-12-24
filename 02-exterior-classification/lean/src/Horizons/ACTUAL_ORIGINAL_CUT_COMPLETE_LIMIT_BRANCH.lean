import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_MINIMAL_TRICHOTOMY_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual cut's nonempty compact limit supplies one complete
original normalized null orbit in one ordinary sheet or the actual
closed intersection. The bounding set is the compact projection of
the *same* minimal phase set, not a closure in a chosen chart. -/
theorem ClassificationInput.original_cut_complete_limit_ordinary_or_corner
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (hCl : ∀ t > 0, (c t).1 ∈ closure (range H.cut.inclusion))
    (hExterior : ∀ t > 0, (c t).1 ∈ closure H.outside) :
    ∃ W : Set M, IsCompact W ∧ W ⊆ sliceEdge (range H.cut.inclusion) ∧
      (W ⊆ H.Hplus ∨ W ⊆ H.Hminus ∨ W ⊆ H.HplusClosed ∩ H.HminusClosed) ∧
      ∃ d : ℝ → M × SpaceTimeModel, (∀ t, (d t).1 ∈ W) ∧
        (∀ t, (⟨d t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K) ∧
        ∀ t, H.OriginalNormalizedNullAt O d t := by
  let p : ℝ → OriginalHorizonPhase M := fun s => ⟨c s⟩
  let P : horizonActualOneSidedPhaseTail p → M := fun x => x.val.raw.1
  have hP : Continuous P := original_horizon_phase_base_continuous.comp continuous_subtype_val
  obtain ⟨φ,_,hN,_,S₀,hS,hNon,hInv,_,hCase⟩ :=
    H.original_cut_compact_null_limit_same_horizon_or_corner O K hK hV hT c h hOrbit hCl hExterior
  obtain ⟨y,hy⟩ := hNon
  let W := P '' S₀
  have hEdge (t : ℝ) (ht : 0 < t) : (p t).raw.1 ∈ sliceEdge (range H.cut.inclusion) :=
    H.original_positive_null_phase_in_cut_closure_lies_in_edge O c h
      (fun s hs => H.original_aux_unit_null_physical_phase_future O K (p s) (hOrbit s hs.le)) hCl t ht
  have hE : W ⊆ sliceEdge (range H.cut.inclusion) := by
    let A : Set (OriginalHorizonPhase M) := (fun z : OriginalHorizonPhase M => z.raw.1) ⁻¹'
      sliceEdge (range H.cut.inclusion)
    have hA : IsClosed A := H.actual_full_cut_original_edge_closed.preimage original_horizon_phase_base_continuous
    have hSub : p '' Ici (1:ℝ) ⊆ A := by
      rintro _ ⟨t,ht,rfl⟩
      exact hEdge t (zero_lt_one.trans_le ht)
    rintro _ ⟨z,_,rfl⟩
    exact closure_minimal hSub hA (mem_iInter.mp z.property 1)
  have hCases : W ⊆ H.Hplus ∨ W ⊆ H.Hminus ∨ W ⊆ H.HplusClosed ∩ H.HminusClosed := by
    rcases hCase with hF|hB|hCo
    · left
      rintro _ ⟨z,hz,rfl⟩
      exact hF hz
    · right; left
      rintro _ ⟨z,hz,rfl⟩
      exact hB hz
    · right; right
      rintro _ ⟨z,hz,rfl⟩
      exact hCo hz
  obtain ⟨hPhysical,_⟩ := H.original_unit_null_actual_compact_minimal_flow O K hK hV hT c h hOrbit
  let d : ℝ → M × SpaceTimeModel := fun t => (φ.eval t y).val.raw
  exact ⟨W,hS.image hP,hE,hCases,d,(fun t => ⟨φ.eval t y,hInv t hy,rfl⟩),
    (fun t => hPhysical _ (φ.eval t y).property),hN y⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_complete_limit_ordinary_or_corner
