import TOD2_REALIZATION_MP_ACTUAL_SAME_ROOT_CUT_WHOLE_AFFINE_GRAPH

/-! The actual collar graph has exactly one closed radial side
at the same physical cut. The local root boundary is produced
using the literal closure in that collar, not a symbolic limit. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1030000

theorem original_actual_affine_graph_positive_side_has_closed_radial_graph
    {S:Type*} [TopologicalSpace S] (lo hi c a:ℝ) :
    let K:=ℝ×Ioo lo hi×S
    let A:Set K:={x|0<x.2.1.val∧x.1=c+a*x.2.1.val}
    closure A={x:K|0≤x.2.1.val∧x.1=c+a*x.2.1.val} := by
  intro K A
  let r:K→ℝ:=fun x=>x.2.1.val
  let t:K→ℝ:=Prod.fst
  have rC : Continuous r:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have tC : Continuous t:=continuous_fst
  have E : IsClosed {x:K|0≤r x∧t x=c+a*r x} :=
    (isClosed_le continuous_const rC).inter (isClosed_eq tC (continuous_const.add (continuous_const.mul rC)))
  refine Subset.antisymm (closure_minimal (fun _ X=>⟨X.1.le,X.2⟩) E) ?_
  intro x X
  let U:=Ioo lo hi
  let f:=fun y:U=>(c+a*y.val,y,x.2.2)
  have F : Continuous f :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).prodMk
      (continuous_id.prodMk continuous_const)
  have R : f x.2.1=x := Prod.ext X.2.symm rfl
  have i : IsOpenEmbedding (Subtype.val:U→ℝ) := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have M : x.2.1∈closure ((Subtype.val:U→ℝ) ⁻¹' Ioi (0:ℝ)) := by
    rw [←i.isOpenMap.preimage_closure_eq_closure_preimage i.continuous,closure_Ioi]
    exact X.1
  have S : f '' ((Subtype.val:U→ℝ) ⁻¹' Ioi (0:ℝ))⊆A := by
    rintro _ ⟨z,Z,rfl⟩
    exact ⟨Z,rfl⟩
  have Y : f x.2.1∈closure (f '' ((Subtype.val:U→ℝ) ⁻¹' Ioi (0:ℝ))) :=
    image_closure_subset_closure_image F (mem_image_of_mem f M)
  exact R ▸ closure_mono S Y

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_affine_graph_positive_side_has_closed_radial_graph
