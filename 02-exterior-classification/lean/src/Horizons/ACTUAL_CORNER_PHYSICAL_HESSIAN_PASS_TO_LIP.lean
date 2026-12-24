import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_FULL_JET_HESSIAN_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Continue the very same first-jet Hessian identity across a true
selected exterior lip. This is an exact closure argument and changes
neither the physical jet nor the right-hand side. -/
theorem horizon_corner_exact_hessian_pass_to_selected_lip
    {X J V : Type*} [TopologicalSpace X] [TopologicalSpace J] [TopologicalSpace V] [T2Space V]
    (S : Set X) (z : X) (hz : z ∈ closure S)
    (H : X → V) (f : X → J) (F : X × J → V)
    (hH : ContinuousAt H z) (hf : ContinuousAt f z) (hF : ContinuousAt F (z,f z))
    (hEq : ∀ x ∈ S, H x = F (x,f x)) : H z = F (z,f z) := by
  have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hC : ContinuousAt (fun x => F (x,f x)) z :=
    hF.tendsto.comp (continuousAt_id.prodMk hf).tendsto
  have he : H =ᶠ[𝓝[S] z] fun x => F (x,f x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hEq x hx
  exact tendsto_nhds_unique (hH.mono_left nhdsWithin_le_nhds)
    ((hC.mono_left nhdsWithin_le_nhds).congr' he.symm)

end
end EMClassification
#print axioms EMClassification.horizon_corner_exact_hessian_pass_to_selected_lip
