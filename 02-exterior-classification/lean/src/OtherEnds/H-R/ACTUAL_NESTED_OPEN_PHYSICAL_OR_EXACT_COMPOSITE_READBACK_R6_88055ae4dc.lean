import TOD6_OTHER_END_ACTUAL_RECIPROCAL_RELATIVE_SCREEN_GERMS_MAKE_AN_OPEN_HOMEOMORPHISM_IN_WHICH_EVERY_SOURCE_POINT_RETAINS_ITS_TRUE_PHYSICAL_BRANCH_READINGS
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

private def tod6_actual_nested_subtype_image_homeomorph {Y:Type*} [TopologicalSpace Y] (S:Set Y) (T:Set S) : T≃ₜ(Subtype.val '' T:Set Y):=by
  classical
  let B:Set Y:=Subtype.val '' T
  have hs(x:B):x.val∈S:=by obtain ⟨w,_,eq⟩:=x.property;rw [←eq];exact w.property
  let g:=fun x:B=>(⟨x.val,hs x⟩:S)
  have ht(x:B):g x∈T:=by
    obtain ⟨w,hw,eq⟩:=x.property
    have same:g x=w:=Subtype.ext eq.symm
    rw [same];exact hw
  have cg:Continuous g:=continuous_subtype_val.subtype_mk hs
  exact
    { toFun:=fun x=>⟨x.val.val,x.val,x.property,rfl⟩,
      invFun:=fun x=>⟨g x,ht x⟩,
      left_inv:=fun x=>Subtype.ext (Subtype.ext rfl),right_inv:=fun x=>Subtype.ext rfl,
      continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun:=cg.subtype_mk ht }

theorem a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge
    {A X Z:Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Z]
    (B:Set A) (C P:Set X) (R:Set Z) (bo:IsOpen B) (co:IsOpen C) (po:IsOpen P) (ro:IsOpen R)
    (e:B≃ₜC) (h:P≃ₜR) (a:B) (shared:(e a).val∈P):
    ∃(U:Set A)(V:Set Z),IsOpen U ∧ a.val∈U ∧ IsOpen V ∧ (h ⟨(e a).val,shared⟩).val∈V ∧
     ∃j:U≃ₜV,∀y:U,∃w:B,∃hp:(e w).val∈P,w.val=y.val ∧ (j y).val=(h ⟨(e w).val,hp⟩).val:=by
  classical
  let T:Set B:=fun b=>(e b).val∈P
  let N:Set R:=fun r=>(h.symm r).val∈C
  have ot:IsOpen T:=po.preimage (continuous_subtype_val.comp e.continuous)
  have openN:IsOpen N:=co.preimage (continuous_subtype_val.comp h.symm.continuous)
  let f:T→P:=fun v=>⟨(e v.val).val,v.property⟩
  let g:N→C:=fun v=>⟨(h.symm v.val).val,v.property⟩
  have hf:Continuous f:=(continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk (fun v:T=>v.property)
  have hg:Continuous g:=(continuous_subtype_val.comp (h.symm.continuous.comp continuous_subtype_val)).subtype_mk (fun v:N=>v.property)
  have hn(v:T):h (f v)∈N:=by change (h.symm (h (f v))).val∈C;rw [h.symm_apply_apply];exact (e v.val).property
  have ht(v:N):e.symm (g v)∈T:=by change (e (e.symm (g v))).val∈P;rw [e.apply_symm_apply];exact (h.symm v.val).property
  let mid:T≃ₜN:=
    { toFun:=fun v=>⟨h (f v),by change (h.symm (h (f v))).val∈C;rw [h.symm_apply_apply];exact (e v.val).property⟩,
      invFun:=fun v=>⟨e.symm (g v),by change (e (e.symm (g v))).val∈P;rw [e.apply_symm_apply];exact (h.symm v.val).property⟩,
      left_inv:=by
        intro y;apply Subtype.ext
        apply e.injective
        rw [e.apply_symm_apply]
        apply Subtype.ext
        change (h.symm (h (f y))).val=(e y.val).val
        rw [h.symm_apply_apply],
      right_inv:=by
        intro x;apply Subtype.ext
        apply h.symm.injective
        rw [h.symm_apply_apply]
        apply Subtype.ext
        change (e (e.symm (g x))).val=(h.symm x.val).val
        rw [e.apply_symm_apply],
      continuous_toFun:=(h.continuous.comp hf).subtype_mk hn,
      continuous_invFun:=(e.symm.continuous.comp hg).subtype_mk ht }
  let i:=tod6_actual_nested_subtype_image_homeomorph B T
  let k:=tod6_actual_nested_subtype_image_homeomorph R N
  let j:=(i.symm.trans mid).trans k
  let b:T:=⟨a,shared⟩
  refine ⟨_,_,bo.isOpenMap_subtype_val _ ot,⟨a,shared,rfl⟩,ro.isOpenMap_subtype_val _ openN,⟨(mid b).val,(mid b).property,rfl⟩,j,?_⟩
  intro y
  let t:=i.symm y
  exact ⟨t.val,t.property,rfl,rfl⟩
end
end EMClassification
#print axioms EMClassification.a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge
