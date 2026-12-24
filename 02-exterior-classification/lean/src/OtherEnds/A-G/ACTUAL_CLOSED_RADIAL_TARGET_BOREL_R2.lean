import TOD6_OTHER_END_ACTUAL_PHYSICAL_CLOSED_ANNULUS_COMPACT_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

theorem other_end_original_closed_radial_target_is_borel
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r : ℝ) (hr : E.R₀ < r) :
    MeasurableSet (E.ι '' {x : SpaceModel | r ≤ ‖x‖}) := by
  let _ : T2Space M := H.hausdorff
  let A := fun n : ℕ => {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : IsCompact (A n) := by
    have heq : A n = closedBall (0 : SpaceModel) (n : ℝ) ∩
        {x : SpaceModel | r ≤ ‖x‖} := by
      ext x
      simp only [A,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
      exact and_comm
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hB (n : ℕ) : MeasurableSet (E.ι '' A n) :=
    ((hA n).image_of_continuousOn (E.smooth.continuousOn.mono
      (fun _ hx => hr.trans_le hx.1))).isClosed.measurableSet
  have he : E.ι '' {x : SpaceModel | r ≤ ‖x‖} = ⋃ n, E.ι '' A n := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.mpr ⟨n,x,⟨hx,hn.le⟩,rfl⟩
    · intro hp
      obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hp
      exact ⟨x,hx.1,rfl⟩
  rw [he]
  exact MeasurableSet.iUnion hB

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_closed_radial_target_is_borel

