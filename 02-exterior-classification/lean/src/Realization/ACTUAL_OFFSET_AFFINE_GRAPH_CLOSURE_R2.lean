import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6
import Mathlib.Topology.Order.OrderClosed

/-! The physical half graph at an arbitrary marked root has
the same graph and the closed radial inequality in its closure. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_offset_affine_graph_closure_is_the_same_closed_side
    {S:Type*} [TopologicalSpace S] (lo hi b c a:ℝ) :
    let K:=ℝ×Ioo lo hi×S
    closure {x:K|b<x.2.1.val∧x.1=c+a*(x.2.1.val-b)}=
      {x:K|b≤x.2.1.val∧x.1=c+a*(x.2.1.val-b)} := by
  intro K
  let r:K→ℝ:=fun x=>x.2.1.val
  let t:K→ℝ:=Prod.fst
  let A:Set K:={x|b<r x∧t x=c+a*(r x-b)}
  let B:Set K:={x|b≤r x∧t x=c+a*(r x-b)}
  change closure A=B
  have rC : Continuous r:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have tC : Continuous t:=continuous_fst
  have E : IsClosed B:=
    (isClosed_le continuous_const rC).inter
      (isClosed_eq tC (continuous_const.add (continuous_const.mul (rC.sub continuous_const))))
  refine Subset.antisymm (closure_minimal (fun _ X=>⟨X.1.le,X.2⟩) E) ?_
  intro x X
  let U:=Ioo lo hi
  let f:=fun y:U=>(c+a*(y.val-b),y,x.2.2)
  have F : Continuous f:=
    (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))).prodMk
      (continuous_id.prodMk continuous_const)
  have R : f x.2.1=x:=Prod.ext X.2.symm rfl
  have i : IsOpenEmbedding (Subtype.val:U→ℝ):=isOpen_Ioo.isOpenEmbedding_subtypeVal
  have M : x.2.1∈closure ((Subtype.val:U→ℝ) ⁻¹' Ioi b) := by
    rw [←i.isOpenMap.preimage_closure_eq_closure_preimage i.continuous,closure_Ioi]
    exact X.1
  have S₀ : f '' ((Subtype.val:U→ℝ) ⁻¹' Ioi b)⊆A := by
    rintro _ ⟨z,Z,rfl⟩
    exact ⟨Z,rfl⟩
  have Y : f x.2.1∈closure (f '' ((Subtype.val:U→ℝ) ⁻¹' Ioi b)) :=
    image_closure_subset_closure_image F (mem_image_of_mem f M)
  exact R ▸ closure_mono S₀ Y

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_offset_affine_graph_closure_is_the_same_closed_side
