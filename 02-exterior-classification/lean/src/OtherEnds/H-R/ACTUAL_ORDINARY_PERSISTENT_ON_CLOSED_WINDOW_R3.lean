import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9
import TOD6_OTHER_END_ACTUAL_NATIVE_ORDINARY_INTRINSIC_PRESSURE_AT_LABEL_R4
import TOD6_OTHER_END_ACTUAL_TRUE_BOUNDARY_ORDINARY_OR_CORNER_R4
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

private theorem original_other_end_label_from_single_cofinal
    {Z : Type*} [TopologicalSpace Z] (E : Set Z) (p : Z) (hOpen : IsOpen E)
    (hC : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (E ∩ V)) :
    E ∈ originalExteriorSideLabels E p := by
  let B : OriginalLocalExteriorBranchPair E p :=
    originalLocalExteriorBranchPairOfSingle E p E Set.univ Filter.univ_mem hOpen
      Subset.rfl inter_subset_left hC
  exact ⟨B,Or.inl rfl⟩

/-- At an ordinary physical horizon point, the very same open exterior
germ persists on its closure throughout a true original ambient
window. No continuation across the opposite closed horizon is used. -/
theorem other_end_actual_ordinary_original_exterior_persists_on_closed_window
    (l : X)
    (hOrd : (l.point ∈ H.HplusClosed ∧ l.point ∉ H.HminusClosed) ∨
      (l.point ∈ H.HminusClosed ∧ l.point ∉ H.HplusClosed)) :
    ∃ W : Set M, IsOpen W ∧ l.point ∈ W ∧ l.germ = 𝓝[H.outside] l.point ∧
      (∀ p ∈ closure H.outside ∩ W, H.outside ∈ originalExteriorSideLabels H.outside p) ∧
      ∀ q : X, q.point ∈ W → q.germ = 𝓝[H.outside] q.point := by
  have hCofInterior (p : M) (hp : p ∈ H.outside) :
      ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (H.outside ∩ V) := by
    let E := (chartAt SpaceTimeModel p).restrOpen H.outside H.actualOutside_isOpen
    have hpE : p ∈ E.source := ⟨mem_chart_source SpaceTimeModel p,hp⟩
    exact original_corner_written_convex_model_cofinal_connected_refinements E Set.univ
      convex_univ p hpE H.outside (fun _ h => iff_of_true h.2 (mem_univ _))
  have hCofOrdinary (q : X)
      (hq : (q.point ∈ H.HplusClosed ∧ q.point ∉ H.HminusClosed) ∨
        (q.point ∈ H.HminusClosed ∧ q.point ∉ H.HplusClosed)) :
      ∀ U ∈ 𝓝 q.point, ∃ V ∈ 𝓝 q.point, V ⊆ U ∧ IsPreconnected (H.outside ∩ V) := by
    obtain ⟨hF,hB⟩ := H.other_end_actual_ordinary_label_has_original_visibility q
    rcases hq with ⟨hP,hM⟩ | ⟨hM,hP⟩
    · obtain ⟨_,_,_,D,_⟩ := H.original_future_horizon_smooth_physical_rigidity hP (hF hM)
      exact D.ordinary_actual_connected_exterior_refinements
    · obtain ⟨_,_,_,D,_⟩ := H.original_past_horizon_smooth_physical_rigidity hM (hB hP)
      simpa only [H.horizonTimeReverse_outside] using D.ordinary_actual_connected_exterior_refinements
  classical
  let W := if l.point ∈ H.HplusClosed then H.HminusClosedᶜ else H.HplusClosedᶜ
  have hW : IsOpen W := by
    dsimp only [W]; split
    · exact isClosed_frontier.isOpen_compl
    · exact isClosed_frontier.isOpen_compl
  have hlW : l.point ∈ W := by
    rcases hOrd with h|h
    · simpa only [W,ite_eq_left h.1,Set.mem_compl_iff] using h.2
    · simpa only [W,ite_eq_right h.2,Set.mem_compl_iff] using h.2
  have hCo (q : X) (hQ : q.point ∈ W) :
      ∀ U ∈ 𝓝 q.point, ∃ V ∈ 𝓝 q.point, V ⊆ U ∧ IsPreconnected (H.outside ∩ V) := by
    by_cases hIn : q.point ∈ H.outside
    · exact hCofInterior q.point hIn
    apply hCofOrdinary q
    rcases H.other_end_actual_original_marked_boundary_has_ordinary_or_corner q hIn with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      dsimp only [W] at hQ
      split at hQ
      · exact hQ h.2
      · exact hQ h.1
  have hRead (q : X) (hq : q.point ∈ W) :
      q.germ = 𝓝[H.outside] q.point :=
    other_end_actual_single_connected_side_forces_original_label H.outside q.point
      H.actualOutside_isOpen (hCo q hq) q rfl
  refine ⟨W,hW,hlW,hRead l hlW,?_,hRead⟩
  intro p hp
  have hSur := original_actual_separated_projection_hits_every_closure_point H.outside
    (fun _ h => Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure h))
  obtain ⟨q,hqp⟩ := hSur ⟨p,hp.1⟩
  have he : q.point = p := congrArg Subtype.val hqp
  rw [←he]
  exact original_other_end_label_from_single_cofinal H.outside q.point H.actualOutside_isOpen
    (hCo q (he.symm ▸ hp.2))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_ordinary_original_exterior_persists_on_closed_window

