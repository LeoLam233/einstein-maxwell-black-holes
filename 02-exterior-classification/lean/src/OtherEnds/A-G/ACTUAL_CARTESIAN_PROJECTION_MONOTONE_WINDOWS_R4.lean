import TOD6_OTHER_END_ACTUAL_COMPACT_CARTESIAN_PROJECTED_FRONTIER_R4
import Mathlib.MeasureTheory.Measure.Continuity
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]

theorem other_end_actual_cartesian_end_has_finite_projected_area_from_windows
    (μ : Measure Y) (P : X →L[ℝ] Y) (e : X) (he : P e = 0)
    (L : X →L[ℝ] ℝ) (heL : 0 < L e)
    (Ω : Set X) (K : ℕ → Set X)
    (hK : ∀ n, IsCompact (K n)) (hMono : Monotone K) (hEx : Ω ⊆ ⋃ n, K n)
    (S : Set Y) (A B : ℕ → Set Y) (c d f : ENNReal)
    (hS : μ S ≤ c) (hA : ∀ n, μ (A n) ≤ d) (hB : ∀ n, μ (B n) ≤ f)
    (hBd : ∀ n, P '' frontier (K n) ⊆ S ∪ A n ∪ B n) :
    μ (P '' Ω) ≤ c+d+f := by
  let Q := fun n => P '' K n
  have hQ : Monotone Q := fun _ _ h => image_mono (hMono h)
  have hSub : P '' Ω ⊆ ⋃ n, Q n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hEx hx)
    exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩
  refine (measure_mono hSub).trans ?_
  rw [hQ.measure_iUnion]
  apply iSup_le
  intro n
  change μ (P '' K n) ≤ _
  rw [other_end_compact_original_projection_equals_cartesian_frontier (K n) (hK n) P e he L heL]
  calc
    _ ≤ μ ((S ∪ A n) ∪ B n) := measure_mono (hBd n)
    _ ≤ μ (S ∪ A n) + μ (B n) := measure_union_le _ _
    _ ≤ (μ S + μ (A n)) + μ (B n) := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ c+d+f := add_le_add (add_le_add hS (hA n)) (hB n)

end
end EMClassification
#print axioms EMClassification.other_end_actual_cartesian_end_has_finite_projected_area_from_windows





