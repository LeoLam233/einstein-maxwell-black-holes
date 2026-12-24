import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Compact limiting frame data admit finitely many actual chart
neighborhoods and a common offset radius. No global continuous
choice of one of those writing charts is made. -/
theorem horizon_compact_frame_finite_chart_common_offset
    {P E ι : Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup E]
    (U : ι → Set (E × P)) (hU : ∀ i, IsOpen (U i))
    (hZero : ∀ p : P, ∃ i, ((0:E),p) ∈ U i) :
    ∃ I : Finset ι, ∃ ε > (0:ℝ), ∀ b : E, ‖b‖ < ε → ∀ p : P,
      ∃ i ∈ I, (b,p) ∈ U i := by
  let K : Set (E × P) := range (fun p : P => ((0:E),p))
  have hC : IsCompact K := isCompact_range (continuous_const.prodMk continuous_id)
  have hCov : K ⊆ ⋃ i, U i := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨i,hi⟩ := hZero p
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨I,hI⟩ := hC.elim_finite_subcover U hU hCov
  let W := ⋃ i ∈ I, U i
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have hZ (p : P) : ((0:E),p) ∈ W := hI ⟨p,rfl⟩
  obtain ⟨ε,hε,hAll⟩ := horizon_generator_compact_frame_common_open_radius W hW hZ
  refine ⟨I,ε,hε,?_⟩
  intro b hb p
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hAll b hb p)
  obtain ⟨hiI,hp⟩ := mem_iUnion.mp hi
  exact ⟨i,hiI,hp⟩

end
end EMClassification
#print axioms EMClassification.horizon_compact_frame_finite_chart_common_offset
