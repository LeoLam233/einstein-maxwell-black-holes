import TOD6_OTHER_END_ACTUAL_RESTRICTING_A_TRUE_LABEL_WINDOW_TO_THE_ACTUAL_PHYSICAL_SECTION_AND_FACE_LOCUS_KEEPS_THE_OPEN_RELATIVE_EDGE_PROJECTION_AND_ITS_SPECIFIC_INVERSE_R2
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

theorem a_physical_homeomorphism_chart_with_any_intrinsic_generator_incidence_lifts_to_the_true_selected_separated_edge_preserving_that_incidence_and_the_exact_paired_base_label
    {Y A:Type*} [TopologicalSpace Y] [TopologicalSpace A]
    {T:Type*} [TopologicalSpace T] (π:Y→A) (l:Y) (side W K Hp Hm:Set A) (L:Set Y) (wo:IsOpen W) (lp:π l∈W)
    (lo:IsOpen L) (ll:l∈L) (F:(closure side∩W:Set A)≃ₜL) (read:∀x:L,(F.symm x).val=π x.val)
    (Q:T→A→Prop):
    let Edge:=K∩closure side∩(Hp∪Hm)
    let Z:=π ⁻¹' (K∩(Hp∪Hm))
    ∀(B:Set T)(C:Set Edge),IsOpen B→IsOpen C→∀(i:B≃ₜC)(a:B),(i a).val.val=π l→(∀v:B,Q v.val (i v).val.val)→
      ∃(B₁:Set T)(C₁:Set Z),IsOpen B₁ ∧ IsOpen C₁ ∧ ∃j:B₁≃ₜC₁,
        (∃u:B₁,u.val=a.val ∧ (j u).val.val=l) ∧ ∀x:B₁,Q x.val (π (j x).val.val):=by
  classical
  intro Edge Z B C bo co i a xa physical
  let P:Set Edge:=Subtype.val ⁻¹' W
  let R:Set Z:=Subtype.val ⁻¹' L
  have transfer:IsOpen P ∧ IsOpen R ∧ ∃g:P≃ₜR,(∀a:P,π (g a).val.val=a.val.val) ∧ (∀b:R,(g.symm b).val.val=π b.val.val):=by
    have commute:Edge=(K∩(Hp∪Hm))∩closure side:=by ext z;change ((z∈K ∧ z∈closure side) ∧ z∈Hp∪Hm) ↔ ((z∈K ∧ z∈Hp∪Hm) ∧ z∈closure side);tauto
    have aux (E:Set A) (e:E=(K∩(Hp∪Hm))∩closure side):
        let PP:Set E:=Subtype.val ⁻¹' W
        IsOpen PP ∧ IsOpen R ∧ ∃g:PP≃ₜR,(∀a:PP,π (g a).val.val=a.val.val) ∧ (∀b:R,(g.symm b).val.val=π b.val.val):=by
      subst E
      exact a_true_closed_side_label_window_restricts_to_reciprocal_open_neighborhoods_of_the_actual_physical_edge_and_its_original_separated_preimage_with_the_same_point_projection π (closure side) W (K∩(Hp∪Hm)) L wo lo F read
    exact aux Edge commute
  obtain ⟨po,ro,g,gpoint,_⟩:=transfer
  have pr:(i a).val∈P:=by change (i a).val.val∈W;rw [xa];exact lp
  have inZ:l∈Z:=by change π l∈K∩(Hp∪Hm);rw [←xa];exact ⟨(i a).val.property.1.1,(i a).val.property.2⟩
  let lZ:Z:=⟨l,inZ⟩
  have inject(s t:L)(eq:π s.val=π t.val):s=t:=F.symm.injective (Subtype.ext ((read s).trans (eq.trans (read t).symm)))
  have centre:(g ⟨(i a).val,pr⟩).val=lZ:=by
    apply Subtype.ext
    let b:R:=g ⟨(i a).val,pr⟩
    have eq:π b.val.val=π l:=(gpoint _).trans xa
    have lbl:(⟨b.val.val,b.property⟩:L)=⟨l,ll⟩:=inject _ _ eq
    exact congrArg (fun v:L=>v.val) lbl
  obtain ⟨B₁,C₁,o₁,inB,o₂,_,j,back⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge B C P R bo co po ro i g a pr
  let a':B₁:=⟨a.val,inB⟩
  have atA:(j a').val=lZ:=by
    obtain ⟨w,active,eq,mark⟩:=back a'
    have same:w=a:=Subtype.ext eq
    subst w
    exact mark.trans centre
  refine ⟨B₁,C₁,o₁,o₂,j,⟨a',rfl,congrArg Subtype.val atA⟩,?_⟩
  intro y
  obtain ⟨w,h,wval,trace⟩:=back y
  have ev:π (j y).val.val=(i w).val.val:=by rw [trace];exact gpoint _
  rw [ev,←wval];exact physical w
end
end EMClassification
#print axioms EMClassification.a_physical_homeomorphism_chart_with_any_intrinsic_generator_incidence_lifts_to_the_true_selected_separated_edge_preserving_that_incidence_and_the_exact_paired_base_label
