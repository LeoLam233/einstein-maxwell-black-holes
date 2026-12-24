import TOD6_OTHER_END_ACTUAL_MEASURABLE_PROJECTED_AREA_ATLAS_R3
import NULL_AREA_MEASURE_ATLAS
import NULL_AREA_NULL_SUBSET_PROJECTED_R3
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]

/-- Globally charge each genuine source label at most once. Its
charted hit must be the same map on overlaps, not a reselected ray. -/
theorem other_end_same_hit_map_area_from_actual_local_label_prices
    (D : Set X) (hD : MeasurableSet D)
    (ν : Measure X) (μ : Measure Y) (F : X → Y) (C : ENNReal)
    (hLocal : ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ P : Set X, MeasurableSet P → P ⊆ D ∩ U → μ (F '' P) ≤ C * ν P) :
    μ (F '' D) ≤ C * ν D := by
  classical
  by_cases hDne : D.Nonempty
  · let _ : Nonempty D := hDne.to_subtype
    choose U ho hu hPrice using fun x : D => hLocal x.val x.property
    have hCov : D ⊆ ⋃ x : D, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
    have hL : IsLindelof D := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
    obtain ⟨seq,hseq⟩ := hL.indexed_countable_subcover U ho hCov
    obtain ⟨P,hm,hSub,hDis,hUnion⟩ := rayFlux_disjoint_borel_pieces
      D (U ∘ seq) hD (fun n => (ho (seq n)).measurableSet) hseq
    have hImg : F '' D ⊆ ⋃ n, F '' P n := by
      rw [←hUnion,Set.image_iUnion]
    have hM : (∑' n, ν (P n)) = ν D := by rw [← measure_iUnion hDis hm,hUnion]
    calc
      μ (F '' D) ≤ μ (⋃ n, F '' P n) := measure_mono hImg
      _ ≤ ∑' n, μ (F '' P n) := measure_iUnion_le _
      _ ≤ ∑' n, C * ν (P n) := ENNReal.tsum_le_tsum (fun n => hPrice (seq n) _ (hm n) (fun x hx => ⟨(show x ∈ D by rw [←hUnion]; exact mem_iUnion.mpr ⟨n,hx⟩),hSub n hx⟩))
      _ = C * ν D := by rw [ENNReal.tsum_mul_left,hM]
  · have h : D = ∅ := not_nonempty_iff_eq_empty.mp hDne
    simp [h]

end
end EMClassification
#print axioms EMClassification.other_end_same_hit_map_area_from_actual_local_label_prices