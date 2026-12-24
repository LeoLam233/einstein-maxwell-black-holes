import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_TRUNCATED_OLD_CUT_CONTAINS_ALL_ORIGINAL_LAMBDA_AND_RETAINS_ITS_LOCAL_LABELLED_CLOSURE_R2
import TOD4_TOD5_S1_ACTUAL_COMPACT_ARTIFICIAL_RIM_GETS_TWO_DISJOINT_TRUE_LABELLED_SIGN_NEIGHBOURHOODS_R6
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_ORIGINAL_RADIAL_TRUNCATION_BUILDS_ITS_TRUE_HAUSDORFF_WEAK_GRAPH_BASE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The artificial transverse rim away from the kept original
far annulus misses the *same labelled old cut closure*. Its base
projection cannot be both in the frontier and in the interior
occupied by every truncated original label. This does not use
disjointness of the ambient projections of the two labelled sides. -/
theorem ClassificationInput.actualS1_actual_transverse_rim_off_the_same_closed_far_tail_misses_the_original_labelled_cut_closure
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore) (x : H.cutInExterior) :
    let L := ActualS1OriginalLabel H
    ∃ r₀>H.R,∀ r≥r₀,
      let K := H.actualS1SelectedTruncatedOldClosure x r
      let Z : Set L := (OriginalExteriorSideGerm.point ⁻¹' (H.selectedEnd.ι '' {v : SpaceModel | r≤‖v‖}))ᶜ
      ∀ (p : L→Y) (A : Set Y) (R : Set L),
        MapsTo p K (interior A) → MapsTo p R (frontier A) → R⊆Z →
        R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ := by
  intro L
  let S₀ := H.otherEndActualSeparatedOriginalCut x.val
  have se : actualS1OriginalInteriorLabels H (H.cutComponent x.val)=S₀ := by
    ext l
    constructor
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
  obtain ⟨r₀,hR,h⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail hCore x
  refine ⟨r₀,hR,?_⟩
  intro r R₀ K Z p A R KP RP RZ l RL Cl
  obtain ⟨_,_,_,_,E⟩ := h r R₀
  have LJ : l∈closure S₀∩Z := ⟨by rwa [se] at Cl,RZ RL⟩
  rw [E] at LJ
  exact (RP RL).2 (KP LJ.1)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_transverse_rim_off_the_same_closed_far_tail_misses_the_original_labelled_cut_closure

