import TOD6_OTHER_END_ACTUAL_TRUE_BRANCH_CLOSURE_STATIONARY_R2
import TOD6_OTHER_END_ACTUAL_SIDE_GERM_TRANSFERS_NEARBY_CLOSURE

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- The native orbit stays in the closure of the defining side throughout
the same nearby lip germ, even when its original side label was given
by a different open representative. -/
theorem other_end_actual_stationary_nearby_lip_stays_in_same_defining_side_closure
    (H : ClassificationInput (M:=M) (S:=S))
    {p : M} (C : OriginalLocalExteriorBranchPair H.outside p)
    (A B D : Set M) (hAB : (A = C.pos ∧ B = C.neg) ∨ (A = C.neg ∧ B = C.pos))
    (hAD : ∀ᶠ z in 𝓝 p, z ∈ D ↔ z ∈ A)
    (j : Y → M) (y₀ : Y) (hj : Tendsto j (𝓝 y₀) (𝓝 p))
    (hJ : ∀ᶠ y in 𝓝 y₀, j y ∈ closure D) :
    ∀ᶠ y in 𝓝 y₀, ∀ᶠ s in 𝓝 (0:ℝ), H.flow.eval s (j y) ∈ closure D := by
  obtain ⟨V,hV,hVp,hCl⟩ := other_end_actual_locally_same_side_has_locally_same_closure D A hAD
  obtain ⟨U,hSub,hU,hUp⟩ := mem_nhds_iff.mp C.window_nhds
  let W := U ∩ V
  have hWo : IsOpen W := hU.inter hV
  have hWp : p ∈ W := ⟨hUp,hVp⟩
  filter_upwards [hj.eventually (hWo.mem_nhds hWp),hJ] with y hy hyD
  have hyA := (hCl (j y) hy.2).mp hyD
  have hOrbit := H.other_end_actual_original_branch_side_orbit_stays_in_same_closure
    C W A B hWo (fun _ z => hSub z.1) hAB (j y) hy hyA
  have hΦ : Continuous (fun t : ℝ => H.flow.eval t (j y)) :=
    H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hNear : ∀ᶠ s in 𝓝 (0:ℝ), H.flow.eval s (j y) ∈ V :=
    hΦ.continuousAt (hV.mem_nhds (by rw [H.flow.zero]; exact hy.2))
  filter_upwards [hOrbit,hNear] with s hs ht
  exact (hCl _ ht).mpr hs

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_stationary_nearby_lip_stays_in_same_defining_side_closure