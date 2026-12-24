import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Bases

open Set Topology

namespace EMClassification

/-- Convert the bounded-return estimate on the original action into Mathlib
properness using the very same compact-preimages certificate. -/
theorem stationaryActionProper_of_compactPreimages {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace (X × X)]
    (act : ℝ → X → X)
    (hc : Continuous fun p : ℝ × X => act p.1 p.2)
    (hK : ∀ K : Set (X × X), IsCompact K →
      IsCompact ((fun p : ℝ × X => (p.2, act p.1 p.2)) ⁻¹' K)) :
    IsProperMap (fun p : ℝ × X => (p.2, act p.1 p.2)) :=
  isProperMap_iff_isCompact_preimage.2 ⟨continuous_snd.prodMk hc, fun _ h => hK _ h⟩

/-- Fixed-time open maps pay the openness of the original quotient projection. -/
theorem stationaryOrbitProjection_isOpen {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] (act : ℝ → X → X) (π : X → Q)
    (hπ : IsQuotientMap π) (hopen : ∀ t, IsOpenMap (act t))
    (horbit : ∀ x y, π x = π y ↔ ∃ t : ℝ, act t x = y) :
    IsOpenQuotientMap π := by
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ hπ
  intro U hU
  apply hπ.isOpen_preimage.mp
  have heq : π ⁻¹' (π '' U) = ⋃ t : ℝ, act t '' U := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ : ∃ x ∈ U, π x = π y := hy
      obtain ⟨t, ht⟩ := (horbit x y).1 hxy
      exact mem_iUnion.2 ⟨t, x, hx, ht⟩
    · intro hy
      obtain ⟨t, x, hx, ht⟩ := mem_iUnion.1 hy
      exact ⟨x, hx, (horbit x y).2 ⟨t,ht⟩⟩
  rw [heq]
  exact isOpen_iUnion fun t => hopen t U hU

/-- The properness certificate for the actual stationary action is sufficient
for separation in the very same orbit quotient. No cross-section is used. -/
theorem stationaryOrbitT2_of_proper {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] (act : ℝ → X → X) (π : X → Q)
    (hπ : IsOpenQuotientMap π)
    (horbit : ∀ x y, π x = π y ↔ ∃ t : ℝ, act t x = y)
    (hp : IsProperMap (fun p : ℝ × X => (p.2, act p.1 p.2))) : T2Space Q := by
  apply (t2Space_iff_of_isOpenQuotientMap hπ).2
  have hEq : {q : X × X | π q.1 = π q.2} =
      range (fun p : ℝ × X => (p.2, act p.1 p.2)) := by
    ext q
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (horbit q.1 q.2).1 h
      exact ⟨(t,q.1), Prod.ext rfl ht⟩
    · rintro ⟨⟨t,x⟩, rfl⟩
      exact (horbit x (act t x)).2 ⟨t,rfl⟩
  rw [hEq]
  exact hp.isClosed_range

/-- Second countability comes from the actual ambient subtype's open quotient
map, not by picking representatives of the orbit classes. -/
theorem stationaryOrbitSecondCountable {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] [SecondCountableTopology X]
    {π : X → Q} (hπ : IsOpenQuotientMap π) : SecondCountableTopology Q :=
  hπ.secondCountableTopology

end EMClassification

open Set Topology

namespace EMClassification

variable {M : Type*} [TopologicalSpace M]

def restrictedOrbitFlow (φ : StationaryFlow M) (D : Set M)
    (hD : ∀ t x, x ∈ D → φ.eval t x ∈ D) (t : ℝ) (x : D) : D :=
  ⟨φ.eval t x.val, hD t x.val x.property⟩

omit [TopologicalSpace M] in
theorem actualOrbitRelation (φ : StationaryFlow M) (D : Set M)
    (hD : ∀ t x, x ∈ D → φ.eval t x ∈ D)
    (x y : D) : Quotient.mk (orbitSetoid φ D) x = Quotient.mk (orbitSetoid φ D) y ↔
      ∃ t, restrictedOrbitFlow φ D hD t x = y := by
  constructor
  · intro he
    have hs : (orbitSetoid φ D).r x y := Quotient.exact he
    obtain ⟨t, ht⟩ := hs
    exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨t, ht⟩
    exact Quotient.sound (show (orbitSetoid φ D).r x y from ⟨t, congrArg Subtype.val ht⟩)

theorem actualOrbitOpenProjection (φ : StationaryFlow M) (D : Set M)
    (hD : ∀ t x, x ∈ D → φ.eval t x ∈ D)
    (hflow : Continuous fun p : ℝ × M => φ.eval p.1 p.2) :
    IsOpenQuotientMap (Quotient.mk (orbitSetoid φ D)) := by
  let π : D → OrbitSpace φ D := Quotient.mk (orbitSetoid φ D)
  let act : ℝ → D → D := restrictedOrbitFlow φ D hD
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hcont (t : ℝ) : Continuous (act t) := by
    apply Continuous.subtype_mk
    exact hflow.comp (continuous_const.prodMk continuous_subtype_val)
  have hleft (t : ℝ) (x : D) : act (-t) (act t x) = x := by
    apply Subtype.ext
    change φ.eval (-t) (φ.eval t x.val) = x.val
    rw [← φ.add, neg_add_cancel, φ.zero]
  have hright (t : ℝ) (x : D) : act t (act (-t) x) = x := by
    apply Subtype.ext
    change φ.eval t (φ.eval (-t) x.val) = x.val
    rw [← φ.add, add_neg_cancel, φ.zero]
  have hopen (t : ℝ) : IsOpenMap (act t) := by
    intro U hU
    have hset : act t '' U = act (-t) ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change act (-t) (act t x) ∈ U
        rwa [hleft]
      · intro hy
        exact ⟨act (-t) y, hy, hright t y⟩
    rw [hset]
    exact hU.preimage (hcont (-t))
  exact stationaryOrbitProjection_isOpen act π hπ hopen (actualOrbitRelation φ D hD)

theorem actualOrbitTopology (φ : StationaryFlow M) (D : Set M)
    (hD : ∀ t x, x ∈ D → φ.eval t x ∈ D)
    (hflow : Continuous fun p : ℝ × M => φ.eval p.1 p.2)
    (hproper : IsProperMap (fun p : ℝ × D => (p.2, restrictedOrbitFlow φ D hD p.1 p.2))) :
    T2Space (OrbitSpace φ D) :=
  stationaryOrbitT2_of_proper (restrictedOrbitFlow φ D hD) _
    (actualOrbitOpenProjection φ D hD hflow) (actualOrbitRelation φ D hD) hproper

theorem actualOrbitSecondCountability [SecondCountableTopology M]
    (φ : StationaryFlow M) (D : Set M) (hD : ∀ t x, x ∈ D → φ.eval t x ∈ D)
    (hflow : Continuous fun p : ℝ × M => φ.eval p.1 p.2) :
    SecondCountableTopology (OrbitSpace φ D) :=
  (actualOrbitOpenProjection φ D hD hflow).secondCountableTopology

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualOutsideOrbitT2
    (H : ClassificationInput (M:=M) (S:=S)) :
    T2Space (OrbitSpace H.flow H.outside) := by
  let _ : T2Space M := H.hausdorff
  exact actualOrbitTopology H.flow H.outside
    (fun t _ hx => H.outside_stationary t hx)
    H.flow_smooth.continuous H.actualOrbitActionMap_proper

theorem ClassificationInput.actualOutsideOrbitOpenProjection
    (H : ClassificationInput (M:=M) (S:=S)) :
    IsOpenQuotientMap (Quotient.mk (orbitSetoid H.flow H.outside)) :=
  actualOrbitOpenProjection H.flow H.outside
    (fun t _ hx => H.outside_stationary t hx) H.flow_smooth.continuous

theorem ClassificationInput.actualOutsideOrbitSecondCountable
    (H : ClassificationInput (M:=M) (S:=S)) :
    SecondCountableTopology (OrbitSpace H.flow H.outside) := by
  let _ : SecondCountableTopology M := H.secondCountable
  exact actualOrbitSecondCountability H.flow H.outside
    (fun t _ hx => H.outside_stationary t hx) H.flow_smooth.continuous

end EMClassification

#print axioms EMClassification.stationaryActionProper_of_compactPreimages
#print axioms EMClassification.stationaryOrbitProjection_isOpen
#print axioms EMClassification.stationaryOrbitT2_of_proper
#print axioms EMClassification.stationaryOrbitSecondCountable
#print axioms EMClassification.restrictedOrbitFlow
#print axioms EMClassification.actualOrbitRelation
#print axioms EMClassification.actualOrbitOpenProjection
#print axioms EMClassification.actualOrbitTopology
#print axioms EMClassification.actualOrbitSecondCountability
#print axioms EMClassification.ClassificationInput.actualOutsideOrbitT2
#print axioms EMClassification.ClassificationInput.actualOutsideOrbitOpenProjection
#print axioms EMClassification.ClassificationInput.actualOutsideOrbitSecondCountable
