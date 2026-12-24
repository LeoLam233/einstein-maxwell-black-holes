import TOD6_OTHER_END_ACTUAL_TWO_TRUE_ANGULAR_READERS_GLUE_CONTINUOUSLY_ON_THE_IRREGULAR_DOUBLE_LOCUS_R2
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

attribute [local instance] Classical.propDecidable

theorem the_piecewise_true_screen_reader_of_a_two_face_edge_is_continuous_in_the_edge_subspace_on_one_full_local_neighborhood_when_its_readers_agree_only_on_the_actual_selected_double_locus
    {X E:Type*} [TopologicalSpace X] [TopologicalSpace E] (p:X) (S A B:Set X) (ca:IsClosed A) (cb:IsClosed B)
    (f g:X→E) (room:∀ᶠ q in 𝓝 p,ContinuousAt f q ∧ ContinuousAt g q ∧
       (q∈S→(q∈A ∨ q∈B) ∧ (q∈A→q∈B→f q=g q))):
    ∀ᶠ q in 𝓝 p,∀h:q∈S,ContinuousAt (fun w:S=>if w.val∈A then f w.val else g w.val) (⟨q,h⟩:S):=by
  classical
  obtain ⟨W,stat,wo,w0⟩:=mem_nhds_iff.mp room
  let C:=S∩W
  let FA:Set C:=(Subtype.val:C→X) ⁻¹' A
  let FB:Set C:=(Subtype.val:C→X) ⁻¹' B
  let s:C→E:=fun v=>f v.val
  let t:C→E:=fun v=>g v.val
  have sf:Continuous s:=continuous_iff_continuousAt.mpr (fun v=>(stat v.property.2).1.comp continuous_subtype_val.continuousAt)
  have st:Continuous t:=continuous_iff_continuousAt.mpr (fun v=>(stat v.property.2).2.1.comp continuous_subtype_val.continuousAt)
  obtain ⟨R,rC,rl,rr⟩:=two_screen_readers_of_a_selected_old_edge_paste_continuously_on_the_true_closed_sheets_if_they_read_the_same_angular_label_on_every_double_point_without_a_regular_cut_switch_locus FA FB (ca.preimage continuous_subtype_val) (cb.preimage continuous_subtype_val) (fun v:C=>((stat v.property.2).2.2 v.property.1).1) s t sf st (fun v h k=>((stat v.property.2).2.2 v.property.1).2 h k)
  let P:=fun w:S=>if w.val∈A then f w.val else g w.val
  let U:Set S:=(Subtype.val:S→X) ⁻¹' W
  have uo:IsOpen U:=wo.preimage continuous_subtype_val
  let j:U→C:=fun v=>⟨v.val.val,v.val.property,v.property⟩
  have jc:Continuous j:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have rep:U.domRestrict P=R ∘ j:=by
    funext v
    by_cases a:v.val.val∈A
    · change (if v.val.val∈A then f v.val.val else g v.val.val)=R (j v)
      rw [ite_eq_left a];exact (rl (show j v∈FA from a)).symm
    · have b:v.val.val∈B:=(((stat v.property).2.2 v.val.property).1).resolve_left a
      change (if v.val.val∈A then f v.val.val else g v.val.val)=R (j v)
      rw [ite_eq_right a];exact (rr (show j v∈FB from b)).symm
  have cr:Continuous (U.domRestrict P):=by rw [rep];exact rC.comp jc
  have ok:ContinuousOn P U:=continuousOn_iff_continuous_domRestrict.mpr cr
  filter_upwards [wo.mem_nhds w0] with q qw
  intro h
  have inU:(⟨q,h⟩:S)∈U:=qw
  exact (ok _ inU).continuousAt (uo.mem_nhds inU)
end
end EMClassification
#print axioms EMClassification.the_piecewise_true_screen_reader_of_a_two_face_edge_is_continuous_in_the_edge_subspace_on_one_full_local_neighborhood_when_its_readers_agree_only_on_the_actual_selected_double_locus
