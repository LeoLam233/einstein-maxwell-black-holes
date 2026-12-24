import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_PERSISTENT_SELECTED_SIDE_WINDOW_IS_AN_OPEN_GRAPH_OF_THE_NATIVE_LABEL_PROJECTION_ON_ITS_TRUE_PHYSICAL_CLOSURE_R3
import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
import TOD6_OTHER_END_ACTUAL_SMALL_ORIGINAL_STATIONARY_MOTIONS_PRESERVE_THE_ACTUAL_LOCAL_CLOSED_SIDE_R5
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

theorem ClassificationInput.each_genuine_original_ordinary_horizon_label_has_an_actual_single_projection_window_whose_closed_physical_side_agrees_with_the_entire_original_exterior_closure_near_the_point
    (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (ord:l.point∈H.Hplus ∨ l.point∈H.Hminus):
    ∃U A:Set M,IsOpen U ∧ l.point∈U ∧ IsOpen A ∧ A⊆H.outside ∧
      l.germ=𝓝[A] l.point ∧ (∀ᶠ x in 𝓝 l.point,x∈closure A↔x∈closure H.outside) ∧
      let L:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U A
      IsOpen L ∧ l∈L ∧ ∃F:(closure A∩U:Set M)≃ₜL,
       (∀x:L,(F.symm x).val=x.val.point) ∧ (∀y:(closure A∩U:Set M),(F y).val.point=y.val ∧ (F y).val.germ=𝓝[A] y.val):=by
  have op:Nonempty (OriginalPersistentExteriorModelWindow H.outside l.point):=by
    rcases ord with f|b
    · exact H.original_visible_future_horizon_has_actual_exterior_atlas_window f.1 f.2
    · exact H.original_visible_past_horizon_has_actual_exterior_atlas_window b.1 b.2
  obtain ⟨W⟩:=op
  obtain ⟨U,A,B,uo,ao,_,_,sub,_,atL,am,pairs⟩:=original_actual_persistent_windows_per_label_for_joint H.outside l W.U W.V W.W W.openU W.center W.pairing
  have keep:∀q∈U,A∈originalExteriorSideLabels H.outside q:=by
    intro q h;obtain ⟨branch,ea,_⟩:=pairs q h
    exact ⟨branch,Or.inl ea.symm⟩
  obtain ⟨lo,F,read,write⟩:=the_open_window_of_any_actual_persistent_selected_side_has_its_true_side_label_as_the_unique_pointwise_inverse_to_the_same_original_physical_projection H.outside U A uo ao keep
  let L:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U A
  have hl:l∈L:=⟨atL,am⟩
  have g:l.germ=𝓝[A] l.point:=by
    let l₀:L:=⟨l,hl⟩
    have w:=write (F.symm l₀)
    rw [F.apply_symm_apply,read] at w;exact w.2
  have ext:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ ord l rfl
  have eq:=(two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l A H.outside g ext).2
  exact ⟨U,A,uo,atL,ao,sub,g,eq,lo,hl,F,read,write⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.each_genuine_original_ordinary_horizon_label_has_an_actual_single_projection_window_whose_closed_physical_side_agrees_with_the_entire_original_exterior_closure_near_the_point
