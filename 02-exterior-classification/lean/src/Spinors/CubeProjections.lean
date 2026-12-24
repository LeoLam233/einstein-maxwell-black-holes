import Mathlib.MeasureTheory.Measure.Prod

/-! C30R finite cubes: exact probability-volume movements of the
three independent directions used in the nested two-point
Poincaré bound. The second path segment uses the new x and
the old z, not the same endpoint copied twice. -/
namespace EMClassification.Tod3.SpinCompactness

open MeasureTheory

section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

noncomputable abbrev cubeProbability : Measure ((X×Y)×Z) := (μ.prod ν).prod κ

theorem cube_last_first_projection :
    MeasurePreserving
      (fun p : (X×Y)×Z => (p.2,p.1.1))
      (cubeProbability μ ν κ) (κ.prod μ) := by
  have p : MeasurePreserving (Prod.fst : X×Y→X) (μ.prod ν) μ := measurePreserving_fst
  have q : MeasurePreserving (id : Z→Z) κ κ := MeasurePreserving.id κ
  have pq : MeasurePreserving (Prod.map Prod.fst id) (cubeProbability μ ν κ) (μ.prod κ) := p.prod q
  have s : MeasurePreserving (Prod.swap : X×Z→Z×X) (μ.prod κ) (κ.prod μ) := Measure.measurePreserving_swap
  exact s.comp pq

theorem actual_mixed_two_point_projection :
    MeasurePreserving
      (fun x : ((X×Y)×Z)×((X×Y)×Z) => (x.1.2,x.2.1.1))
      ((cubeProbability μ ν κ).prod (cubeProbability μ ν κ)) (κ.prod μ) := by
  have pz : MeasurePreserving (Prod.snd : (X×Y)×Z→Z)
      (cubeProbability μ ν κ) κ := measurePreserving_snd
  have p₁ : MeasurePreserving (Prod.fst : (X×Y)×Z→X×Y)
      (cubeProbability μ ν κ) (μ.prod ν) := measurePreserving_fst
  have p₂ : MeasurePreserving (Prod.fst : X×Y→X) (μ.prod ν) μ := measurePreserving_fst
  exact pz.prod (p₂.comp p₁)

#print axioms cube_last_first_projection
#print axioms actual_mixed_two_point_projection

end
end EMClassification.Tod3.SpinCompactness
