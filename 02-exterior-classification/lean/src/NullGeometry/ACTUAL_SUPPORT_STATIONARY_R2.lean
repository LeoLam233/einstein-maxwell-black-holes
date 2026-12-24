import TOD6_ACTUAL_DISTRIBUTION_SUPPORT_R2
import TOD6_TEST_SUPPORT_HOMEOMORPH_R2

open Set Filter Function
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

/-- Stationarity of the actual limiting distribution sends its
actual relative support to itself. Compact smooth tests are
transported by the genuine complete stationary homeomorphism. -/
theorem actualNullAreaSupport_stationary {V : Set M}
    (hV : ∀ t : ℝ, MapsTo (H.flow.eval t) V V) (t : ℝ) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    MapsTo (H.flow.eval t) (H.actualNullAreaSupport P V) (H.actualNullAreaSupport P V) := by
  simp only [Set.MapsTo]
  intro x hx
  refine ⟨hV t hx.1,?_⟩
  intro O hO hxO hOV
  let e := H.actualStationaryHomeomorph t
  let e' := H.actualStationaryHomeomorph (-t)
  let U := e ⁻¹' O
  have hU : IsOpen U := hO.preimage e.continuous
  have hxU : x ∈ U := hxO
  have hVU : U ⊆ V := by
    intro y hy
    have hh := hV (-t) (hOV (show H.flow.eval t y ∈ O from hy))
    rw [← H.flow.add,neg_add_cancel,H.flow.zero] at hh
    exact hh
  obtain ⟨φ,hφ,hK,hφU,hne⟩ := H.actualNullAreaSupport_nonzero_test hU hVU hx hxU
  let ψ := φ ∘ e'
  have hψ : ContMDiff STModel 𝓘(ℝ) ∞ ψ := hφ.comp (H.metric_stationary (-t)).1
  have hψK : HasCompactSupport ψ := nullArea_test_hasCompactSupport_homeomorph e' hK
  refine ⟨ψ,hψ,hψK,?_,?_⟩
  · change tsupport (φ ∘ e') ⊆ O
    rw [nullArea_test_tsupport_homeomorph]
    intro y hy
    have h := hφU hy
    change H.flow.eval t (H.flow.eval (-t) y) ∈ O at h
    rwa [← H.flow.add,add_neg_cancel,H.flow.zero] at h
  · change H.actualNullAreaDistribution _ (φ ∘ H.flow.eval (-t)) ≠ 0
    rw [H.actualNullAreaDistribution_limit_stationary hφ (-t)]
    exact hne

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_stationary
