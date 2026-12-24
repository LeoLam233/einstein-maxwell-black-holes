import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem the_open_window_of_any_actual_persistent_selected_side_has_its_true_side_label_as_the_unique_pointwise_inverse_to_the_same_original_physical_projection
    {X:Type*} [TopologicalSpace X] (E U A:Set X) (uo:IsOpen U) (ao:IsOpen A)
    (keep:∀q∈U,A∈originalExteriorSideLabels E q):
    let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels E)
    let L:Set Z:=OriginalExteriorSideGerm.sideWindow U A
    IsOpen L ∧ ∃F:(closure A∩U:Set X)≃ₜL,
      (∀x:L,(F.symm x).val=x.val.point) ∧
      (∀y:(closure A∩U:Set X),(F y).val.point=y.val ∧ (F y).val.germ=𝓝[A] y.val):=by
  classical
  intro Z L
  have matchL(x:Z)(mem:x∈L):x.point∈closure A ∧ x.germ=𝓝[A] x.point:=by
    have pos(C:OriginalLocalExteriorBranchPair E x.point)(eq:A=C.pos):x.point∈closure A ∧ x.germ=𝓝[A] x.point:=by
      rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E x.point C x rfl with h|h
      · simpa only [eq] using h
      · have h1:C.pos∈x.germ:=eq ▸ mem.2
        have h2:C.neg∈x.germ:=by rw [h.2];exact self_mem_nhdsWithin
        have emp:(∅:Set X)∈x.germ:=by rw [←Set.disjoint_iff_inter_eq_empty.mp C.disjoint_sides];exact inter_mem h1 h2
        let _ : NeBot x.germ:=x.germ_neBot
        exact (Filter.empty_notMem _ emp).elim
    obtain ⟨B,plus|minus⟩:=keep x.point mem.1
    · exact pos B plus
    · exact pos B.swap minus
  obtain ⟨F,read⟩:=OriginalExteriorSideGerm.side_window_homeomorph_original_closure_reads_point (sheets:=originalExteriorSideLabels E) U A (fun q h=>keep q h.2) matchL
  refine ⟨OriginalExteriorSideGerm.isOpen_side_window U A uo ao,F,read,?_⟩
  intro y
  have ev:((F y).val:Z).point=y.val:=by simpa only [F.symm_apply_apply] using (read (F y)).symm
  exact ⟨ev,ev ▸ (matchL (F y).val (F y).property).2⟩
end
end EMClassification
#print axioms EMClassification.the_open_window_of_any_actual_persistent_selected_side_has_its_true_side_label_as_the_unique_pointwise_inverse_to_the_same_original_physical_projection
