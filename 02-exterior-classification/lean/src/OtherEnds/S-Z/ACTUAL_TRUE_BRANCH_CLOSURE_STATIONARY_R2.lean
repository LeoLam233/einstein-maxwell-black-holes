import TOD6_HORIZON_ACTUAL_SEPARATED_CONNECTED_PATCH_SELECTS_SIDE
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
import DOC_ACTUAL_COMPACT_STATIONARY_ACTION_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- On every sufficiently close point of the closure of the *same*
labeled exterior side, the original stationary orbit remains in that
closure for both signs of a short time. The other branch may be empty. -/
theorem other_end_actual_original_branch_side_orbit_stays_in_same_closure
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (C : OriginalLocalExteriorBranchPair H.outside p)
    (U A B : Set M) (hU : IsOpen U) (hSub : U ⊆ C.window)
    (hAB : (A = C.pos ∧ B = C.neg) ∨ (A = C.neg ∧ B = C.pos))
    (q : M) (hq : q ∈ U) (hCl : q ∈ closure A) :
    ∀ᶠ s in 𝓝 (0:ℝ), H.flow.eval s q ∈ closure A := by
  have hA : IsOpen A := hAB.elim (fun h => h.1.symm ▸ C.pos_open) (fun h => h.1.symm ▸ C.neg_open)
  have hB : IsOpen B := hAB.elim (fun h => h.2.symm ▸ C.neg_open) (fun h => h.2.symm ▸ C.pos_open)
  have hDis : Disjoint A B := by rcases hAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact C.disjoint_sides; exact C.disjoint_sides.symm
  have hIn : A ⊆ H.outside := hAB.elim (fun h => h.1.symm ▸ C.pos_in) (fun h => h.1.symm ▸ C.neg_in)
  have hCov : H.outside ∩ U ⊆ A ∪ B := by
    intro z hz
    have h := C.cover (show z ∈ H.outside ∩ C.window from ⟨hz.1,hSub hz.2⟩)
    rcases hAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.elim Or.inr Or.inl
  let Φ : ℝ × M → M := fun z => H.flow.eval z.1 z.2
  have hΦ : Continuous Φ := H.flow_smooth.continuous
  have hRoom : Φ ⁻¹' U ∈ 𝓝 ((0:ℝ),q) := hΦ.continuousAt (hU.mem_nhds (by
    change H.flow.eval 0 q ∈ U; rwa [H.flow.zero]))
  obtain ⟨a,ha,b,hb,hProd⟩ := mem_nhds_prod_iff.mp hRoom
  obtain ⟨ε,hε,hI⟩ := Metric.mem_nhds_iff.mp ha
  let I := ball (0:ℝ) ε
  have hInear : I ∈ 𝓝 (0:ℝ) := ball_mem_nhds _ hε
  filter_upwards [hInear] with s hs
  let _ : NeBot (𝓝[A] q) := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hNear : ∀ᶠ y in 𝓝[A] q, y ∈ b := nhdsWithin_le_nhds hb
  have hE : ∀ᶠ y in 𝓝[A] q, H.flow.eval s y ∈ closure A := by
    filter_upwards [hNear,self_mem_nhdsWithin] with y hy hAy
    let F := fun t => H.flow.eval t y
    have hCont : Continuous F := hΦ.comp (continuous_id.prodMk continuous_const)
    have hMap : F '' I ⊆ A ∪ B := by
      rintro z ⟨t,ht,rfl⟩
      have hh : (t,y) ∈ a ×ˢ b := ⟨hI ht,hy⟩
      exact hCov ⟨H.outside_stationary t (hIn hAy),hProd hh⟩
    have hPre := (convex_ball (0:ℝ) ε).isPreconnected.image F hCont.continuousOn
    have hY : y ∈ F '' I := ⟨0,mem_ball_self hε,H.flow.zero y⟩
    have hS : F s ∈ F '' I := ⟨s,hs,rfl⟩
    rcases original_connected_exterior_patch_selects_one_of_two_sides (F '' I) A B
      hPre hA hB hDis hMap with h|h
    · exact subset_closure (h hS)
    · exact False.elim ((disjoint_left.mp hDis) hAy (h hY))
  have hC : Continuous (H.flow.eval s) := hΦ.comp (continuous_const.prodMk continuous_id)
  exact isClosed_closure.mem_of_tendsto (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hE

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_branch_side_orbit_stays_in_same_closure