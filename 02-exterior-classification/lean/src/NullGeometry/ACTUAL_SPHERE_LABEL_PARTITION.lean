import NULL_AREA_ACTUAL_SPHERE_INTEGRAL
import NULL_AREA_REGULAR_COVER_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Disjoint true label cells owned by genuine spherical charts;
each cell has compact closure inside its assigned chart. Thus
local density integrability and exact label counts can coexist. -/
theorem nullArea_actualSphereLabelPartition (a₀ : ActualEndUnitSphere) :
    ∃ a : ℕ → ActualEndUnitSphere, ∃ C K : ℕ → Set ActualEndUnitSphere,
      Pairwise (Disjoint on C) ∧ (⋃ n, C n) = univ ∧
      ∀ n, MeasurableSet (C n) ∧ C n ⊆ K n ∧ IsCompact (K n) ∧
        K n ⊆ (extChartAt LabelPlaneModel (a n)).source := by
  classical
  let _ : Nonempty ActualEndUnitSphere := ⟨a₀⟩
  let S := fun a : ActualEndUnitSphere => (extChartAt LabelPlaneModel a).source
  have hK (a : ActualEndUnitSphere) :
      ∃ K : Set ActualEndUnitSphere, IsCompact K ∧ a ∈ interior K ∧ K ⊆ S a :=
    exists_compact_subset (isOpen_extChartAt_source a) (mem_extChartAt_source a)
  choose K hCompact hIn hSub using hK
  have hCover : univ ⊆ ⋃ a, interior (K a) := fun a _ => mem_iUnion.mpr ⟨a,hIn a⟩
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover (fun a => interior (K a))
    (fun _ => isOpen_interior) hCover
  let V : ℕ → Set ActualEndUnitSphere := fun n => interior (K (a n))
  obtain ⟨C,hC,hV,hDis,hAll⟩ := rayFlux_disjoint_borel_pieces univ V MeasurableSet.univ
    (fun _ => isOpen_interior.measurableSet) ha
  exact ⟨a,C,K ∘ a,hDis,hAll,fun n => ⟨hC n,(hV n).trans interior_subset,hCompact _,hSub _⟩⟩

end
end EMClassification
#print axioms EMClassification.nullArea_actualSphereLabelPartition
