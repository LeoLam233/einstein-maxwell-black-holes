import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_TOPOLOGY_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]

/-- A compact set of physical bases has finitely many genuine chart
buffers. Each written buffer is restricted to the original K, so a
timelike observer constructed only on K suffices for phase compactness. -/
theorem horizon_actual_compact_base_finite_written_buffers
    (K : Set M) (hK : IsCompact K) :
    ∃ I : Finset M, ∃ C : M → Set SpaceTimeModel,
      (∀ p ∈ I, IsCompact (C p) ∧ C p ⊆ (extChartAt STModel p).target ∧
        ∀ z ∈ C p, (extChartAt STModel p).symm z ∈ K) ∧
      ∀ x ∈ K, ∃ p ∈ I, x ∈ (extChartAt STModel p).source ∧ extChartAt STModel p x ∈ C p := by
  classical
  have hSmall (p : M) : ∃ r > 0,
      closedBall (extChartAt STModel p p) r ⊆ (extChartAt STModel p).target := by
    have hO : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
    have hpt := (extChartAt STModel p).map_source (mem_extChartAt_source p)
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hpt)
    exact ⟨r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hB⟩
  choose r hr hR using hSmall
  let V := fun p : M => (extChartAt STModel p).source ∩
    ((extChartAt STModel p) ⁻¹' ball (extChartAt STModel p p) (r p))
  have hV (p : M) : IsOpen (V p) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hn := (isOpen_extChartAt_source p).mem_nhds hx.1
    have hc := (continuousOn_extChartAt p).continuousAt hn
    exact inter_mem hn (hc.preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))
  have hCov : K ⊆ ⋃ p, V p := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_extChartAt_source x,mem_ball_self (hr x)⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover V hV hCov
  let C := fun p : M => closedBall (extChartAt STModel p p) (r p) ∩ ((extChartAt STModel p).symm ⁻¹' K)
  refine ⟨I,C,?_,?_⟩
  · intro p _
    let B := closedBall (extChartAt STModel p p) (r p)
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let j : B → M := fun z => (extChartAt STModel p).symm z.val
    have hj : Continuous j := continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_extChartAt_symm p).mono (hR p))
    have hClosed : IsClosed (j ⁻¹' K) := hK.isClosed.preimage hj
    have hIm := (hClosed.isCompact).image continuous_subtype_val
    have hEq : (Subtype.val : B → SpaceTimeModel) '' (j ⁻¹' K) = C p := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,hw⟩
      · intro hz
        exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    exact ⟨hEq ▸ hIm,fun z hz => hR p hz.1,fun z hz => hz.2⟩
  · intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hpI,hpV⟩ := mem_iUnion.mp hp
    exact ⟨p,hpI,hpV.1,ball_subset_closedBall hpV.2,
      by simpa only [mem_preimage,(extChartAt STModel p).left_inv hpV.1] using hx⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_compact_base_finite_written_buffers
