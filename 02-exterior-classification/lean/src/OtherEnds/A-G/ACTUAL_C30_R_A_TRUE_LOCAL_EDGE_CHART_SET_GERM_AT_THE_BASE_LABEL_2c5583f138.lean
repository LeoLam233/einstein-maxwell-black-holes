import TOD6_OTHER_END_ACTUAL_NESTED_OPEN_PHYSICAL_OR_SEPARATED_EDGE_PATCHES_COMPOSE_TO_ONE_OPEN_ANGULAR_CHART_WITH_THE_EXACT_COMPOSITE_READBACK_R6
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

theorem the_homeomorphism_of_an_extended_spacelike_graph_transfers_with_its_whole_original_generator_origin_relation_to_the_selected_separated_finite_face_using_only_the_equality_of_the_two_set_germs
    {A Y:Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (S T:Set Y) (l:Y) (same:∀ᶠ q in 𝓝 l,q∈S↔q∈T)
    (Q:A→Y→Prop)(B:Set A)(C:Set S)(bo:IsOpen B)(co:IsOpen C)(i:B≃ₜC)(a:B)(xa:(i a).val.val=l)
    (physical:∀v:B,Q v.val (i v).val.val):
    ∃(B₁:Set A)(C₁:Set T),IsOpen B₁ ∧ IsOpen C₁ ∧ ∃j:B₁≃ₜC₁,
      (∃v:B₁,v.val=a.val ∧ (j v).val.val=l) ∧ ∀y:B₁,Q y.val (j y).val.val:=by
  classical
  obtain ⟨O,keep,oo,ol⟩:=_root_.mem_nhds_iff.mp same
  let P:Set S:=Subtype.val ⁻¹' O
  let R:Set T:=Subtype.val ⁻¹' O
  have po:IsOpen P:=oo.preimage continuous_subtype_val
  have ro:IsOpen R:=oo.preimage continuous_subtype_val
  let g:P≃ₜR:=
    { toFun:=fun p=>⟨⟨p.val.val,(keep p.property).mp p.val.property⟩,p.property⟩,
      invFun:=fun r=>⟨⟨r.val.val,(keep r.property).mpr r.val.property⟩,r.property⟩,
      left_inv:=fun _=>Subtype.ext (Subtype.ext rfl),right_inv:=fun _=>Subtype.ext (Subtype.ext rfl),
      continuous_toFun:=((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _,
      continuous_invFun:=((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hit:(i a).val∈P:=by change (i a).val.val∈O;rw [xa];exact ol
  obtain ⟨U,V,ou,au,ov,_,j,trace⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge B C P R bo co po ro i g a hit
  have exactQ(y:U):∃w:B,w.val=y.val ∧ (j y).val.val=(i w).val.val:=by
    obtain ⟨w,_,eq,rd⟩:=trace y
    exact ⟨w,eq,congrArg Subtype.val rd⟩
  let y₀:U:=⟨a.val,au⟩
  have pair:(j y₀).val.val=l:=by
    obtain ⟨w,eq,mark⟩:=exactQ y₀
    have wa:w=a:=Subtype.ext eq
    exact mark.trans ((congrArg (fun w:B=>(i w).val.val) wa).trans xa)
  refine ⟨U,V,ou,ov,j,⟨y₀,rfl,pair⟩,?_⟩
  intro y
  obtain ⟨w,eq,mark⟩:=exactQ y
  rw [←eq,mark];exact physical w
end
end EMClassification
#print axioms EMClassification.the_homeomorphism_of_an_extended_spacelike_graph_transfers_with_its_whole_original_generator_origin_relation_to_the_selected_separated_finite_face_using_only_the_equality_of_the_two_set_germs
