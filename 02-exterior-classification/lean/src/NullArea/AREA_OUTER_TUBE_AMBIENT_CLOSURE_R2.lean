import NULL_AREA_ACTUAL_PAST_STATIONARY_R2
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY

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

/-- A stationary-invariant tail with a closed uniform timelike margin
cannot accumulate at the future sheet of the same DOC. The margin
comes from the original asymptotic Killing normalization. -/
theorem actualStationaryTail_closure_inside
    {C : Set M} (hC : C ⊆ H.saturatedEnd)
    (hInv : ∀ t : ℝ, MapsTo (H.flow.eval t) C C)
    (hFuture : ∀ p ∈ closure C, FutureTimelike H.g H.timeDirection p (H.T p))
    {x : M} (hx : x ∈ closure C)
    (hxF : x ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    x ∈ H.outside := by
  have hline (t : ℝ) :
      FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)) := by
    have h := H.stationary_futureTimelike t x (H.T x) (hFuture x hx)
    have hd : MDifferentiableAt STModel STModel (H.flow.eval t) x :=
      (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
    rwa [stationaryGenerator_pushforward H.flow H.T H.complete_generator t x hd] at h
  have h₁ : Chronological H.g H.timeDirection x (H.flow.eval 1 x) := by
    have h := actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator x hline (show (0:ℝ) < 1 from zero_lt_one)
    rwa [H.flow.zero] at h
  have hcont : Continuous (H.flow.eval 1) := (H.metric_stationary 1).1.continuous
  have hy : H.flow.eval 1 x ∈ closure C :=
    closure_mono (hInv 1).image_subset (image_closure_subset_closure_image hcont ⟨x,hx,rfl⟩)
  have ho := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction x
  have hMeet := (mem_closure_iff_nhds.mp hy) _ (ho.mem_nhds h₁)
  obtain ⟨p,hp,hCp⟩ := hMeet
  exact ⟨⟨p,hC hCp,hp⟩,hxF⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualStationaryTail_closure_inside
