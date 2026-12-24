import DOC_ACTUAL_FIXED_END_CYLINDER_R2
import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND
import CAUSAL
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An actual first-arrival family with times in a fixed bounded window
projects into one compact causal diamond in the original exterior. -/
theorem ClassificationInput.actualFixedSphereConnectors_compactDiamond
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R) (B : ℝ) :
    let A : Set H.outside := Subtype.val ⁻¹'
      (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R})
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    ∃ D : Set H.outside, IsCompact D ∧
      ∀ p ∈ A, ∀ q ∈ A, ∀ t ∈ Icc (0 : ℝ) B, ∀ r : H.outside,
        CausalIn H.g H.timeDirection H.outside p r →
        CausalIn H.g H.timeDirection H.outside r (φ t q) → r ∈ D := by
  let A : Set H.outside := Subtype.val ⁻¹'
    (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R})
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let F : ℝ × H.outside → H.outside := fun u => φ u.1 u.2
  let K := A ∪ F '' (Icc (0 : ℝ) B ×ˢ A)
  have hA : IsCompact A := (H.actualFixedEndSphere_compact hR).1
  have hF : Continuous F := continuous_snd.comp H.actualOrbitActionMap_continuous
  have hK : IsCompact K := hA.union ((isCompact_Icc.prod hA).image hF)
  obtain ⟨D,hD,h⟩ := H.actualProjectedConnectors_compactDiamond x hx K hK
  refine ⟨D,hD,?_⟩
  intro p hp q hq t ht r hpr hrq
  have hpK : p ∈ K := Or.inl hp
  have hqK : φ t q ∈ K := Or.inr ⟨(t,q),⟨ht,hq⟩,rfl⟩
  exact h p hpK (φ t q) hqK r hpr hrq

end EMClassification

open Set

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def actualFirstArrivalTimes (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (A B : Set M) : Set ℝ :=
  {t | ∃ x∈A, ∃ y∈B, Chronological g V x (φ.eval t y)}

/-- Approximate the infimum through actual connections, with both
endpoint spheres and the whole time bound fixed. Positivity is paid by
the original-cut arrival lemma after projection. -/
theorem actualFirstArrival_infimum_bracket
    (g : MetricField M) (V : (x : M) → TVec x) (φ : StationaryFlow M)
    (A B : Set M) (a : ℝ) (ha : a ∈ actualFirstArrivalTimes g V φ A B)
    (hpos : ∀ t ∈ actualFirstArrivalTimes g V φ A B, 0<t) :
    let L := sInf (actualFirstArrivalTimes g V φ A B)
    0 ≤ L ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      ∃ t ∈ Icc 0 (a+1), L ≤ t ∧ t < L+ε ∧
        ∃ x∈A, ∃ y∈B, Chronological g V x (φ.eval t y) := by
  let S := actualFirstArrivalTimes g V φ A B
  let L := sInf S
  have hlo : BddBelow S := ⟨0,fun t ht => (hpos t ht).le⟩
  have hne : S.Nonempty := ⟨a,ha⟩
  have hLa : L ≤ a := csInf_le hlo ha
  refine ⟨le_csInf hne (fun t ht => (hpos t ht).le),?_⟩
  intro ε hε
  have hLT : sInf S < L+ε := lt_add_of_pos_right L hε.1
  obtain ⟨t,ht,htL⟩ := exists_lt_of_csInf_lt hne hLT
  exact ⟨t,⟨(hpos t ht).le,by linarith [hLa,hε.2]⟩,csInf_le hlo ht,htL,ht⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFixedSphereConnectors_compactDiamond
#print axioms EMClassification.actualFirstArrival_infimum_bracket
