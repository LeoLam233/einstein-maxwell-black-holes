import TOD6_HORIZON_ACTUAL_SEPARATED_SINGLE_CONVEX_ACTUAL_CHART_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_SINGLE_PHYSICAL_BUFFER_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem original_written_chart_closure_reads_model_closure
    (a : OpenPartialHomeomorph X Y) (Q : Set Y) {p : X} (hp : p ∈ a.source) :
    p ∈ closure (a.source ∩ a ⁻¹' Q) ↔ a p ∈ closure Q := by
  constructor
  · intro hc
    apply mem_closure_iff_nhds.mpr
    intro W hW
    have ha := a.continuousOn.continuousAt (a.open_source.mem_nhds hp)
    obtain ⟨x,hx,hQ⟩ := mem_closure_iff_nhds.mp hc (a ⁻¹' W) (ha.tendsto hW)
    exact ⟨a x,hx,hQ.2⟩
  · intro hc
    apply mem_closure_iff_nhds.mpr
    intro W hW
    have ht := a.open_target.mem_nhds (a.map_source hp)
    have ha := a.symm.continuousOn.continuousAt ht
    have hW' : W ∈ 𝓝 (a.symm (a p)) := by rwa [a.left_inv hp]
    obtain ⟨y,hy,hQ⟩ := mem_closure_iff_nhds.mp hc _ (inter_mem ht (ha.tendsto hW'))
    exact ⟨a.symm y,hy.2,a.map_target hy.1,by simpa only [mem_preimage,a.right_inv hy.1] using hQ⟩

theorem original_actual_one_convex_chart_produces_physical_buffer
    (E : Set X) (p : X) (a : OpenPartialHomeomorph X Y) (hp : p ∈ a.source)
    (Q : Set Y) (hQo : IsOpen Q) (hQc : Convex ℝ Q)
    (h : ∀ x ∈ a.source, x ∈ E ↔ a x ∈ Q) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' U ⊆ K := by
  let V := a.source ∩ a ⁻¹' Q
  have hVo : IsOpen V := a.continuousOn.isOpen_inter_preimage a.open_source hQo
  have hVE : V ⊆ E := fun x hx => (h x hx.1).mpr hx.2
  have hCV : E ∩ a.source ⊆ V := fun x hx => ⟨hx.2,(h x hx.2).mp hx.1⟩
  have hV : ∀ x ∈ a.source, x ∈ V ↔ a x ∈ Q := fun _ hx =>
    ⟨fun hw => hw.2,fun hw => ⟨hx,hw⟩⟩
  refine original_actual_persistent_single_model_produces_physical_buffer E a.source V
    a.open_source p hp ?_ a (closure Q) isClosed_closure Subset.rfl ?_
  · intro q hq
    exact ⟨originalLocalExteriorBranchPairOfSingle E q V a.source
      (a.open_source.mem_nhds hq) hVo hVE hCV
      (original_corner_written_convex_model_cofinal_connected_refinements a Q hQc q hq V hV),rfl,rfl⟩
  · intro q hq
    exact original_written_chart_closure_reads_model_closure a Q hq

end
end EMClassification
#print axioms EMClassification.original_written_chart_closure_reads_model_closure
#print axioms EMClassification.original_actual_one_convex_chart_produces_physical_buffer