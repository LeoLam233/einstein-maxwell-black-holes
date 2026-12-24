import C30RPublishedAndActualSectionEndAcceptance
import Consequences
import ClosedEnds
import Unique

/- Instantiation of the two tests using the actual theorem in the distribution. -/
namespace EMClassification.C30RAudit
open scoped Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem forward (H : ClassificationInput (M:=M) (S:=S))
    (hc : H.HasOneOriginalClosedPhysicalAFDecomposition) : readout H :=
  from_statement H
    (actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{u,v}.1 M S H hc)

theorem fixed_total_arbitrary_multiplicity (m : ℝ) (hm : 0 < m)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ (P : MPCenters k) (A : AmbientRealization), (∑ i, P.mass i) = m ∧
      A.hasInnerEndCount k ∧ A.readsMP P ∧ A.hasLiteralC30ROriginalCompactCut := by
  obtain ⟨P,hP⟩ := distinct_centres_fixed_mass k (by omega) m hm
  obtain ⟨A,he,hr,hc⟩ :=
    actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{0,0}.2.2 k hk P
  exact ⟨P,A,hP,he,hr,hc⟩

-- Proves consistency of simultaneous choices of two different k for the same m.
theorem two_and_three (m : ℝ) (hm : 0 < m) :
    (∃ (P : MPCenters 2) (A : AmbientRealization), (∑ i, P.mass i) = m ∧
      A.hasInnerEndCount 2 ∧ A.readsMP P ∧ A.hasLiteralC30ROriginalCompactCut) ∧
    (∃ (P : MPCenters 3) (A : AmbientRealization), (∑ i, P.mass i) = m ∧
      A.hasInnerEndCount 3 ∧ A.readsMP P ∧ A.hasLiteralC30ROriginalCompactCut) :=
  ⟨fixed_total_arbitrary_multiplicity m hm 2 (by decide),
   fixed_total_arbitrary_multiplicity m hm 3 (by decide)⟩

theorem from_end_geometry (H : ClassificationInput (M:=M) (S:=S))
    (charts : ∀ i : Fin H.endCount, ∃ f : SpaceModel → M,
      ContinuousOn f {x | (H.finiteEnds i).R₀ ≤ ‖x‖} ∧
      Set.EqOn f (H.finiteEnds i).ι {x | (H.finiteEnds i).R₀ < ‖x‖}) :
    readout H := forward H (from_closed_representatives H charts)

theorem unique_positive_count (H : ClassificationInput (M:=M) (S:=S))
    (h : noInnerEscape H) : ∃! k : ℕ, 0 < k ∧ Counts H k := by
  obtain ⟨out,ho,k,hk,he,_⟩ := forward H ((exact_compactness H).mpr h)
  have hcount : Counts H k := ⟨out,ho,he⟩
  exact ⟨k,⟨hk,hcount⟩,fun _ hl => same_k H hl.2 hcount⟩

-- Feed a realized spacetime back into the forward direction, without a supplied model.
def recovers (A : AmbientRealization) (k : ℕ) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  noInnerEscape A.data ∧ readout A.data ∧ ∀ l, Counts A.data l ↔ l=k

theorem round_trip (A : AmbientRealization) {k : ℕ}
    (he : A.hasInnerEndCount k) (hc : A.hasLiteralC30ROriginalCompactCut) : recovers A k := by
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  have closed : A.data.HasOneOriginalClosedPhysicalAFDecomposition :=
    A.data.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mpr hc
  have count : Counts A.data k := he
  refine ⟨(exact_compactness A.data).mp closed, forward A.data closed, ?_⟩
  intro l
  exact ⟨fun h => same_k A.data h count, fun h => h.symm ▸ count⟩

theorem realized_KN (p : KNParameters) :
    ∃ A : AmbientRealization, A.readsKN p ∧ recovers A 1 := by
  obtain ⟨A,he,hr,hc⟩ :=
    actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{0,0}.2.1 p
  exact ⟨A,hr,round_trip A he hc⟩

theorem realized_MP {k : ℕ} (hk : 2 ≤ k) (P : MPCenters k) :
    ∃ A : AmbientRealization, A.readsMP P ∧ recovers A k := by
  obtain ⟨A,he,hr,hc⟩ :=
    actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{0,0}.2.2 k hk P
  exact ⟨A,hr,round_trip A he hc⟩

#print axioms from_end_geometry
#print axioms unique_positive_count
#print axioms round_trip
#print axioms realized_KN
#print axioms realized_MP
#print axioms forward
#print axioms fixed_total_arbitrary_multiplicity
#print axioms two_and_three
end
end EMClassification.C30RAudit
