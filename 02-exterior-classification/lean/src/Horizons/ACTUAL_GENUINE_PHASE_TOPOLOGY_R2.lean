import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS

open Set Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Type wrapper for genuine physical phase coordinates. Its topology
is entered through the original chart maps rather than by declaring
the bare labels in M × SpaceTimeModel to be globally continuous. -/
structure OriginalHorizonPhase (M : Type*) where
  raw : M × SpaceTimeModel

def originalHorizonPhaseChartWrite (p : M)
    (z : {z : GeodesicState // z.1 ∈ (extChartAt STModel p).target}) :
    OriginalHorizonPhase M := ⟨ClassificationInput.phaseOut p z.val⟩

instance originalHorizonPhaseTopology : TopologicalSpace (OriginalHorizonPhase M) where
  IsOpen U := ∀ p : M, IsOpen (originalHorizonPhaseChartWrite p ⁻¹' U)
  isOpen_univ := fun _ => by rw [preimage_univ]; exact isOpen_univ
  isOpen_inter U V hU hV := fun p => (hU p).inter (hV p)
  isOpen_sUnion US hUS := by
    intro p
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun U hU => hUS U hU p)

theorem original_horizon_phase_chart_write_continuous (p : M) :
    Continuous (originalHorizonPhaseChartWrite p) :=
  continuous_def.mpr (fun _ h => h p)

theorem original_horizon_phase_base_continuous :
    Continuous (fun q : OriginalHorizonPhase M => q.raw.1) := by
  apply continuous_def.mpr
  intro U hU p
  have hB : Continuous (fun z : {z : GeodesicState // z.1 ∈ (extChartAt STModel p).target} =>
      (extChartAt STModel p).symm z.val.1) := by
    rw [← continuousOn_univ]
    exact (continuousOn_extChartAt_symm p).comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun z _ => z.property)
  exact hB.isOpen_preimage U hU

end
end EMClassification
#print axioms EMClassification.original_horizon_phase_chart_write_continuous
#print axioms EMClassification.original_horizon_phase_base_continuous
