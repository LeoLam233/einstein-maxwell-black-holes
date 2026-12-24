import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY
import NULL_AREA_TEST_PRODUCT_R4

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Support of the actual wave distribution *relative to* a
stationary invariant open region V, defined using compact tests,
not a hypothesized density on the horizon. -/
def actualNullAreaSupport (Q V : Set M) : Set M :=
  {x | x ∈ V ∧ ∀ O : Set M, IsOpen O → x ∈ O → O ⊆ V →
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O ∧ H.actualNullAreaDistribution Q φ ≠ 0}

theorem actualNullAreaSupport_nonzero_test {Q V O : Set M} (hO : IsOpen O)
    (hOV : O ⊆ V) {x : M} (hx : x ∈ H.actualNullAreaSupport Q V) (hxO : x ∈ O) :
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O ∧ H.actualNullAreaDistribution Q φ ≠ 0 :=
  hx.2 O hO hxO hOV

theorem actualNullAreaSupport_relatively_closed (Q V : Set M) :
    IsClosed ((Subtype.val : V → M) ⁻¹' H.actualNullAreaSupport Q V) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  classical
  have hn : ¬ ∀ O : Set M, IsOpen O → x.val ∈ O → O ⊆ V →
      ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ O ∧ H.actualNullAreaDistribution Q φ ≠ 0 :=
    fun h => hx ⟨x.property,h⟩
  push Not at hn
  obtain ⟨O,hO,hxO,hOV,hz⟩ := hn
  have hN : (Subtype.val : V → M) ⁻¹' O ∈ 𝓝 x :=
    (hO.preimage continuous_subtype_val).mem_nhds hxO
  filter_upwards [hN] with y hy
  intro hyS
  obtain ⟨φ,hφ,hK,hφO,hnz⟩ := H.actualNullAreaSupport_nonzero_test hO hOV hyS hy
  exact hnz (hz φ hφ hK hφO)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_nonzero_test
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_relatively_closed
