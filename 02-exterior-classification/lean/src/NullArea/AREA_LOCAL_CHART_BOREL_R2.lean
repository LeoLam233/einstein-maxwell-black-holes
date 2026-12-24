import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Bases

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace EMClassification

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- An actual ray-admissible parameter set is Borel once each admitted
point has an open chart where its intersection is Borel. The chart
cover is obtained from the given countable basis, not a measurable
selection of geodesic chains or of parameter endpoints. -/
theorem measurableSet_from_local_basis {A : Set X} {B : Set (Set X)}
    (hb : IsTopologicalBasis B) (hcount : B.Countable)
    (h : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ MeasurableSet (U ∩ A)) :
    MeasurableSet A := by
  let C : Set (Set X) := {U ∈ B | MeasurableSet (U ∩ A)}
  have hsub : C ⊆ B := fun _ hU => hU.1
  let _ : Countable C := (hcount.mono hsub).to_subtype
  have he : A = ⋃ U : C, U.val ∩ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨U,hU,hxU,hAm⟩ := h x hx
      obtain ⟨W,hWB,hxW,hWU⟩ := hb.mem_nhds_iff.mp (hU.mem_nhds hxU)
      have hme : MeasurableSet (W ∩ A) := by
        have hWopen := hb.isOpen hWB
        have hh : W ∩ A = W ∩ (U ∩ A) := by
          ext z
          exact ⟨fun hz => ⟨hz.1,hWU hz.1,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩
        rw [hh]
        exact hWopen.measurableSet.inter hAm
      exact mem_iUnion.mpr ⟨⟨W,hWB,hme⟩,hxW,hx⟩
    · intro hx
      obtain ⟨U,hxU⟩ := mem_iUnion.mp hx
      exact hxU.2
  rw [he]
  exact MeasurableSet.iUnion fun U : C => U.property.2

end EMClassification
#print axioms EMClassification.measurableSet_from_local_basis
