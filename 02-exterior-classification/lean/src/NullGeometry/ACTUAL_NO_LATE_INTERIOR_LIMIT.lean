import HORIZON_ACTUAL_PROPER_LIMIT

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- After an actual exponential-conjugacy argument has transported
a fixed physical interior point, convergence to another interior
point directly contradicts the already verified proper action. -/
theorem stationary_no_late_interior_limit (p : H.outside) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop atTop) {q : M} (hq : q ∈ H.outside) :
    ¬ Tendsto (fun n => H.flow.eval (τ n) p.val) atTop (𝓝 q) := by
  intro ht
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let _ : LocallyCompactSpace H.outside := H.actualOutside_isOpen.locallyCompactSpace
  let q' : H.outside := ⟨q,hq⟩
  let z := fun n => (H.actualOrbitActionMap (τ n,p)).2
  have ht' : Tendsto z atTop (𝓝 q') := tendsto_subtype_rng.mpr ht
  obtain ⟨K,hK,hqK,_⟩ := exists_compact_subset (isOpen_univ : IsOpen (univ : Set H.outside))
    (mem_univ q')
  have hN : K ∈ 𝓝 q' := mem_interior_iff_mem_nhds.mp hqK
  exact H.stationary_no_late_compact_hits p K hK hτ (ht'.eventually hN)

/-- The natural-time sequence delivered by recurrence escapes
to positive infinity in the original real stationary parameter. -/
theorem recurrence_times_tendsto_atTop {N : ℕ → ℕ} (hN : ∀ n, n < N n) :
    Tendsto (fun n => (N n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨m,hm⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop m] with n hn
  have hb : (m:ℝ) ≤ N n := by exact_mod_cast hn.trans (hN n).le
  exact hm.le.trans hb

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.stationary_no_late_interior_limit
#print axioms EMClassification.ClassificationInput.recurrence_times_tendsto_atTop
