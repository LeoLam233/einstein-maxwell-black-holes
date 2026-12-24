import TOD6_HORIZON_ACTUAL_SEPARATED_CONNECTED_PATCH_SELECTS_SIDE
import Mathlib.Topology.NhdsWithin

open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]

/-- If a second good chart's selected side contains the first germ,
its own connected smaller subwindow cannot leave the first label.
This is the chart-independent equality of the genuine physical germs. -/
theorem original_connected_side_overlap_has_same_germ
    (p : X) (C C' D V : Set X) (hp : p ∈ closure C)
    (hC : IsOpen C) (hC' : IsOpen C') (hDis : Disjoint C C')
    (hV : V ∈ 𝓝 p) (hD : D ∈ 𝓝[C] p)
    (hConn : IsPreconnected (D∩V)) (hCover : D∩V ⊆ C∪C') :
    𝓝[C] p = 𝓝[D] p := by
  have hF : NeBot (𝓝[C] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hV₁ : V ∈ 𝓝[C] p := nhdsWithin_le_nhds hV
  have hMeet : (C ∩ (D∩V)).Nonempty :=
    Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin (inter_mem hD hV₁))
  obtain ⟨x,hxC,hxDV⟩ := hMeet
  have hSub : D∩V ⊆ C := by
    rcases original_connected_exterior_patch_selects_one_of_two_sides (D∩V) C C'
      hConn hC hC' hDis hCover with h|h
    · exact h
    · exact (disjoint_left.mp hDis hxC (h hxDV)).elim
  have hCD : C ∈ 𝓝[D] p :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V,hV,fun x hx => hSub ⟨hx.2,hx.1⟩⟩
  exact le_antisymm (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hD))
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hCD))

end EMClassification
#print axioms EMClassification.original_connected_side_overlap_has_same_germ
