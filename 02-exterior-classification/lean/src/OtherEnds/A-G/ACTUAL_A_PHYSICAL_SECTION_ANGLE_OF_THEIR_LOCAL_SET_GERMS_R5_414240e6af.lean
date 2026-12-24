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

theorem the_angle_chart_of_the_extended_local_graph_transfers_to_the_actual_distinguished_separated_edge_from_equality_of_set_germs_at_its_original_label_without_identifying_the_two_global_sets
    {A Y:Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (S T:Set Y) (l:Y) (same:∀ᶠ q in 𝓝 l,q∈S↔q∈T)
    (hp hm:Set Y) (up down:Y→A)
    (B:Set A)(C:Set S)(bo:IsOpen B)(co:IsOpen C)(x:C)(atx:x.val.val=l)
    (i:B≃ₜC)(one:∀v:B,(i v).val.val∈hp→up (i v).val.val=v.val)
    (two:∀v:B,(i v).val.val∈hm→down (i v).val.val=v.val):
    ∃(B₁:Set A)(C₁:Set T),IsOpen B₁ ∧ IsOpen C₁ ∧ (∃q:C₁,q.val.val=l) ∧
      ∃j:B₁≃ₜC₁,(∀y:B₁,(j y).val.val∈hp→up (j y).val.val=y.val) ∧
        (∀y:B₁,(j y).val.val∈hm→down (j y).val.val=y.val):=by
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
  let a:=i.symm x
  have xa:(i a).val.val=l:=by dsimp only [a];rw [i.apply_symm_apply];exact atx
  have hit:(i a).val∈P:=by change (i a).val.val∈O;rw [xa];exact ol
  obtain ⟨U,V,ou,_,ov,mark,j,trace⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge B C P R bo co po ro i g a hit
  refine ⟨U,V,ou,ov,⟨⟨_,mark⟩,xa⟩,j,?_,?_⟩
  · intro y act
    obtain ⟨w,h,eq,rd⟩:=trace y
    have match':(j y).val.val=(i w).val.val:=congrArg Subtype.val rd
    rw [match'] at act ⊢;exact (one w act).trans eq
  · intro y act
    obtain ⟨w,h,eq,rd⟩:=trace y
    have match':(j y).val.val=(i w).val.val:=congrArg Subtype.val rd
    rw [match'] at act ⊢;exact (two w act).trans eq
end
end EMClassification
#print axioms EMClassification.the_angle_chart_of_the_extended_local_graph_transfers_to_the_actual_distinguished_separated_edge_from_equality_of_set_germs_at_its_original_label_without_identifying_the_two_global_sets
