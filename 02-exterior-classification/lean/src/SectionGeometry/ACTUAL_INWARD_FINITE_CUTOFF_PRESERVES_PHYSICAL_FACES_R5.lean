import TOD4_S1_ACTUAL_COMPACT_INWARD_FLOW_ALL_FACES_R3

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Partition of unity gluing does not bend a fixed face
conormal at the given point. Positivity is independent of the
Killing direction and is required only for active faces. -/
theorem actualS1_physical_finite_inward_mixture
    {I : Type*} (S : Finset I) (χ : I→ℝ)
    (v : I→SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]ℝ)
    (p : ∀ i∈S,0≤χ i) (mass : (∑ i∈S,χ i)=1)
    (pos : ∀ i∈S,0<χ i→0<L (v i)) :
    0<L (∑ i∈S,χ i • v i) := by
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  have N (i : I) (X : i∈S) : 0≤χ i*L (v i) := by
    rcases lt_or_eq_of_le (p i X) with J|J
    · exact (mul_pos J (pos i X J)).le
    · rw [←J,zero_mul]
  have H : ∃ i∈S,0<χ i := by
    by_contra! H
    have Z : ∀ j∈S,χ j=0 := fun j J=>le_antisymm (H j J) (p j J)
    rw [Finset.sum_eq_zero Z] at mass
    exact zero_ne_one mass
  obtain ⟨i,X,H⟩ := H
  exact (mul_pos H (pos i X H)).trans_le (Finset.single_le_sum N X)

theorem actualS1_native_smooth_finite_inward_field_pays_each_actual_face
    {I J : Type*} (S : Finset I) (O K : Set SpaceTimeModel)
    (d : J→SpaceTimeModel→ℝ)
    (χ : I→SpaceModel→ℝ) (a : SpaceTimeModel→SpaceModel)
    (v : I→SpaceTimeModel→SpaceTimeModel)
    (smχ : ∀ i∈S,ContDiffOn ℝ ∞ (χ i∘a) O)
    (smv : ∀ i∈S,ContDiffOn ℝ ∞ (v i) O)
    (p : ∀ x∈K,∀ i∈S,0≤χ i (a x))
    (mass : ∀ x∈K,(∑ i∈S,χ i (a x))=1)
    (pos : ∀ j x,x∈K→d j x=0→∀ i∈S,0<χ i (a x)→0<fderiv ℝ (d j) x (v i x)) :
    let Z := fun x=>∑ i∈S,χ i (a x) • v i x
    ContDiffOn ℝ ∞ Z O ∧ ∀ j x,x∈K→d j x=0→0<fderiv ℝ (d j) x (Z x) := by
  intro Z
  refine ⟨?_,?_⟩
  · classical
    have aux (U : Finset I) (H : ∀ i∈U,ContDiffOn ℝ ∞ (fun x=>χ i (a x) • v i x) O) :
        ContDiffOn ℝ ∞ (fun x=>∑ i∈U,χ i (a x) • v i x) O := by
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:SpaceTimeModel)))
      | @insert i V n ih =>
        simp only [Finset.sum_insert n]
        exact (H i (Finset.mem_insert_self _ _)).add
          (ih (fun j J=>H j (Finset.mem_insert_of_mem J)))
    exact aux S (fun i I=>(smχ i I).smul (smv i I))
  · intro j x X Z'
    exact actualS1_physical_finite_inward_mixture S (fun i=>χ i (a x)) (fun i=>v i x)
      (fderiv ℝ (d j) x) (p x X) (mass x X) (pos j x X Z')

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_physical_finite_inward_mixture
#print axioms EMClassification.Tod4.actualS1_native_smooth_finite_inward_field_pays_each_actual_face