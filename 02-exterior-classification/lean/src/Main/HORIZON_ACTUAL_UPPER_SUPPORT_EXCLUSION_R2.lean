import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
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

/-- The chronological contradiction in the upper support construction:
backward translates of points in a common true DOC compact cannot
converge into I⁺ of the selected saturated end. The limiting point
need not itself belong to the DOC. -/
theorem stationary_backtranslate_compact_not_future (x : SpaceModel) (hx : H.R < ‖x‖)
    (K : Set H.outside) (hK : IsCompact K) {p : ℕ → H.outside}
    (hP : ∀ᶠ n in atTop, p n ∈ K) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {q : M} (hq : Tendsto (fun n => H.flow.eval (-(τ n)) (p n).val) atTop (𝓝 q)) :
    q ∉ chronoFuture H.g H.timeDirection H.saturatedEnd := by
  rintro ⟨y,hy,hyq⟩
  let γ := fun t : ℝ => H.flow.eval t (H.selectedEnd.ι x)
  have htail : H.selectedEnd.ι x ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  obtain ⟨a,hay⟩ := (H.actualOriginalTail_sandwich x hx y hy).1
  obtain ⟨_,b,hB⟩ := H.actualFixedEndCompactBracket x hx K hK
  have ho : IsOpen {u : M | Chronological H.g H.timeDirection (γ a) u} :=
    chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction (γ a)
  have hlow : ∀ᶠ n in atTop, Chronological H.g H.timeDirection (γ a)
      (H.flow.eval (-(τ n)) (p n).val) :=
    hq.eventually (ho.eventually_mem (hay.trans hyq))
  have hl : ∀ᶠ n in atTop, b-a+1 ≤ τ n := (tendsto_atTop.1 hτ) _
  obtain ⟨n,hnK,hnL,hnT⟩ := (hP.and (hlow.and hl)).exists
  have hup := H.stationary_chronological (-(τ n)) ((hB (p n) hnK).2)
  have hshift : H.flow.eval (-(τ n)) (γ b) = γ (b-τ n) := by
    unfold γ
    rw [← H.flow.add,show -(τ n)+b = b-τ n by ring]
  rw [hshift] at hup
  have hline : Chronological H.g H.timeDirection (γ (b-τ n)) (γ a) :=
    actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator (H.selectedEnd.ι x) (H.futureGeneratorOnOriginalTailOrbit htail)
      (by linarith)
  let aDOC := H.originalTailStationaryLine (H.selectedEnd.ι x) htail a
  exact H.outside_chronological_irrefl aDOC (hnL.trans (hup.trans hline))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.stationary_backtranslate_compact_not_future
