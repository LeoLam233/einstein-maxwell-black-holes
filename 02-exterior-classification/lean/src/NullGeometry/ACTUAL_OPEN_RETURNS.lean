import TOD6_ACTUAL_DISTRIBUTION_TESTSPACE_R3
import NULL_AREA_ACTUAL_PAST_STATIONARY_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Arbitrarily late returns in any open part of the original
ray region meeting the support of the original limiting wave.
The bound is precisely the finite ray area cap proved upstream. -/
theorem actualNullAreaSupport_open_returns {V O : Set M}
    (hV : ∀ t : ℝ, MapsTo (H.flow.eval t) V V)
    (hO : IsOpen O) (hOV : O ⊆ V) {C : ℝ}
    (hCap : let P := chronoPast H.g H.timeDirection H.saturatedEnd
      ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → (∀ x, φ x ∈ Icc (0:ℝ) 1) → H.actualNullAreaDistribution P φ ∈ Icc (0:ℝ) C)
    (hMeet : let P := chronoPast H.g H.timeDirection H.saturatedEnd
      (O ∩ H.actualNullAreaSupport P V).Nonempty) (N : ℕ) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    ∃ n > N, ∃ x ∈ O ∩ H.actualNullAreaSupport P V, H.flow.eval (n:ℝ) x ∈ O := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let Z := H.actualNullAreaSupport P V
  let T := nullAreaTestSpace V
  let μ := H.actualNullAreaDistribution_linear P V
  let G := H.flow.eval 1
  obtain ⟨x,hxO,hxZ⟩ := hMeet
  obtain ⟨φ,hφ,hK,hSupp,hI,hPos⟩ := H.actualNullAreaSupport_positive_test
    (fun f hf hk hs hr => (hCap f hf hk hs hr).1) hO hOV hxZ hxO
  let f : T := ⟨φ,hφ,hK,hSupp.trans hOV⟩
  let e := fun n : ℕ => H.actualStationaryHomeomorph (n:ℝ)
  have ht (u : T) (n : ℕ) : (u.val ∘ e n) ∈ T := by
    refine ⟨u.property.1.comp (H.metric_stationary (n:ℝ)).1,
      nullArea_test_hasCompactSupport_homeomorph (e n) u.property.2.1,?_⟩
    rw [nullArea_test_tsupport_homeomorph]
    intro y hy
    have hz := hV (-(n:ℝ)) (u.property.2.2 hy)
    change H.flow.eval (-(n:ℝ)) (H.flow.eval (n:ℝ) y) ∈ V at hz
    rwa [← H.flow.add,neg_add_cancel,H.flow.zero] at hz
  let tr := fun (u : T) n => (⟨u.val ∘ e n,ht u n⟩ : T)
  have htr (u : T) (n : ℕ) (q : M) : (tr u n).val q = u.val ((G^[n]) q) := by
    change u.val (H.flow.eval (n:ℝ) q) = u.val ((H.flow.eval 1)^[n] q)
    rw [H.actualTimeOne_iterate]
  have hinv (u : T) (n : ℕ) : μ (tr u n) = μ u :=
    H.actualNullAreaDistribution_limit_stationary u.property.1 (n:ℝ)
  have hm (u : T) (hr : ∀ x, u.val x ∈ Icc (0:ℝ) 1) : μ u ≤ C :=
    (hCap _ u.property.1 u.property.2.1 u.property.2.2 hr).2
  have hProducts {n : ℕ} (fs : Fin n → T) : ∃ b : T,
      ∀ y, b.val y = 1-∏ j, (1-(fs j).val y) :=
    ⟨⟨_,nullAreaTestSpace_recurrence_polynomial V Finset.univ fs⟩,fun _ => rfl⟩
  have hc : Continuous G := (H.actualStationaryHomeomorph 1).continuous
  have hZ : MapsTo G Z Z := H.actualNullAreaSupport_stationary hV 1
  obtain ⟨n,hn,q,hq,hReturn⟩ := horizon_positive_test_returns μ
    (H.actualNullAreaDistribution_linear_local P V) C hm G hc hZ tr htr hinv hProducts
    f hSupp hPos hI N
  exact ⟨n,hn,q,hq,H.actualTimeOne_iterate n q ▸ hReturn⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_open_returns
