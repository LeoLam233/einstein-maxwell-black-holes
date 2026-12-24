import HORIZON_ACTUAL_UPPER_SUPPORT_EXCLUSION_R2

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

/-- Direct fixed-parameter upper-support contradiction. Only the two
actual ambient limits are needed; the true interior compact and
upstairs points are constructed from the interior supposition. -/
theorem actual_upper_support_excludes_outside (x : SpaceModel) (hx : H.R < ‖x‖)
    {z : ℕ → M} {w q : M} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hw : Tendsto z atTop (𝓝 w))
    (hq : Tendsto (fun n => H.flow.eval (-(τ n)) (z n)) atTop (𝓝 q))
    (hqI : q ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    w ∉ H.outside := by
  classical
  intro hwI
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let _ : LocallyCompactSpace H.outside := H.actualOutside_isOpen.locallyCompactSpace
  let w' : H.outside := ⟨w,hwI⟩
  let z' := fun n => if h : z n ∈ H.outside then (⟨z n,h⟩ : H.outside) else w'
  have hE : ∀ᶠ n in atTop, z n ∈ H.outside := hw.eventually (H.actualOutside_isOpen.mem_nhds hwI)
  have hZ : (fun n => (z' n).val) =ᶠ[atTop] z := by
    filter_upwards [hE] with n hn
    simp only [z',dite_eq_left hn]
  have hW : Tendsto z' atTop (𝓝 w') := tendsto_subtype_rng.mpr (hw.congr' hZ.symm)
  obtain ⟨K,hK,hwK,_⟩ := exists_compact_subset (isOpen_univ : IsOpen (univ : Set H.outside))
    (mem_univ w')
  have hN := hW.eventually (mem_interior_iff_mem_nhds.mp hwK)
  have hA : Tendsto (fun n => H.flow.eval (-(τ n)) (z' n).val) atTop (𝓝 q) := by
    apply hq.congr'
    filter_upwards [hZ] with n hn
    rw [hn]
  exact (H.stationary_backtranslate_compact_not_future x hx K hK hN hτ hA) hqI

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_upper_support_excludes_outside

