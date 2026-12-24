import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_PERSISTENT_SELECTED_SIDE_WINDOW_IS_AN_OPEN_GRAPH_OF_THE_NATIVE_LABEL_PROJECTION_ON_ITS_TRUE_PHYSICAL_CLOSURE_R3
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

theorem a_true_closed_side_label_window_restricts_to_reciprocal_open_neighborhoods_of_the_actual_physical_edge_and_its_original_separated_preimage_with_the_same_point_projection
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (π:Y→X) (C W K:Set X) (L:Set Y) (wo:IsOpen W) (lo:IsOpen L)
    (F:(C∩W:Set X)≃ₜL) (read:∀x:L,(F.symm x).val=π x.val):
    let E:Set X:=K∩C
    let Z:Set Y:=π ⁻¹' K
    let P:Set E:=Subtype.val ⁻¹' W
    let R:Set Z:=Subtype.val ⁻¹' L
    IsOpen P ∧ IsOpen R ∧ ∃i:P≃ₜR,(∀y:P,π (i y).val.val=y.val.val) ∧
      (∀x:R,(i.symm x).val.val=π x.val.val):=by
  classical
  intro E Z P R
  let u:P→(C∩W:Set X):=fun y=>⟨y.val.val,y.val.property.2,y.property⟩
  let l:R→L:=fun x=>⟨x.val.val,x.property⟩
  have ev(y:(C∩W:Set X)):π (F y).val=y.val:=by simpa only [F.symm_apply_apply] using (read (F y)).symm
  let toF:P→R:=fun y=>⟨⟨(F (u y)).val,by change π (F (u y)).val∈K;rw [ev];exact y.val.property.1⟩,(F (u y)).property⟩
  let inv:R→P:=fun x=>⟨⟨(F.symm (l x)).val,by rw [read];exact x.val.property,(F.symm (l x)).property.1⟩,(F.symm (l x)).property.2⟩
  have cu:Continuous u:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have cl:Continuous l:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have fw:Continuous (fun y:P=>(F (u y)).val):=continuous_subtype_val.comp (F.continuous.comp cu)
  have bw:Continuous (fun x:R=>(F.symm (l x)).val):=continuous_subtype_val.comp (F.symm.continuous.comp cl)
  let i:P≃ₜR:=
    { toFun:=toF,invFun:=inv,
      left_inv:=by
        intro y
        apply Subtype.ext;apply Subtype.ext
        change (F.symm (F (u y))).val=y.val.val
        rw [F.symm_apply_apply],
      right_inv:=by
        intro x
        apply Subtype.ext;apply Subtype.ext
        change (F (F.symm (l x))).val=x.val.val
        rw [F.apply_symm_apply],
      continuous_toFun:=(fw.subtype_mk _).subtype_mk _,continuous_invFun:=(bw.subtype_mk _).subtype_mk _ }
  exact ⟨wo.preimage continuous_subtype_val,lo.preimage continuous_subtype_val,i,fun y=>ev (u y),fun x=>read (l x)⟩
end
end EMClassification
#print axioms EMClassification.a_true_closed_side_label_window_restricts_to_reciprocal_open_neighborhoods_of_the_actual_physical_edge_and_its_original_separated_preimage_with_the_same_point_projection
