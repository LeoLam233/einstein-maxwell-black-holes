import TOD6_OTHER_END_ACTUAL_DOUBLE_ARRIVAL_COMPACT
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

/-- Any Euclidean frontier point of the compact original K_t
is a true radius-level or one of the two true arrival levels.
There is no extraneous boundary from the open part of S_0. -/
theorem other_end_actual_compact_arrival_frontier_three_original_levels
    (O K : Set Y) (hO : IsOpen O) (hK : IsClosed K)
    (r a b : Y → ℝ) (R t : ℝ)
    (hr : ContinuousOn r O) (ha : ContinuousOn a O) (hb : ContinuousOn b O)
    (hRead : ∀ x, x ∈ K ↔ x ∈ O ∧ R ≤ r x ∧ a x ≤ t ∧ b x ≤ t)
    {x : Y} (hx : x ∈ frontier K) :
    r x = R ∨ a x = t ∨ b x = t := by
  have hF : x ∈ closure K ∧ x ∉ interior K := hx
  have hMem : x ∈ K := hK.closure_eq ▸ hF.1
  obtain ⟨hxO,hrx,hax,hbx⟩ := (hRead x).mp hMem
  by_contra! hn
  have hN : O ∈ 𝓝 x := hO.mem_nhds hxO
  have hRn : {z | R < r z} ∈ 𝓝 x :=
    (hr.continuousAt hN).tendsto (isOpen_Ioi.mem_nhds (lt_of_le_of_ne hrx (Ne.symm hn.1)))
  have hAn : {z | a z < t} ∈ 𝓝 x :=
    (ha.continuousAt hN).tendsto (isOpen_Iio.mem_nhds (lt_of_le_of_ne hax hn.2.1))
  have hBn : {z | b z < t} ∈ 𝓝 x :=
    (hb.continuousAt hN).tendsto (isOpen_Iio.mem_nhds (lt_of_le_of_ne hbx hn.2.2))
  have hNK : K ∈ 𝓝 x := by
    filter_upwards [hN,hRn,hAn,hBn] with y hy hR hA hB
    exact (hRead y).mpr ⟨hy,hR.le,hA.le,hB.le⟩
  exact hF.2 (mem_interior_iff_mem_nhds.mpr hNK)

end
end EMClassification
#print axioms EMClassification.other_end_actual_compact_arrival_frontier_three_original_levels