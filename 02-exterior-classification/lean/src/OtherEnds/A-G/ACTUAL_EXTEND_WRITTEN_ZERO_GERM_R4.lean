import TOD6_OTHER_END_ACTUAL_AMBIENT_COMPACT_NEIGHBORHOOD_R3

import TOD6_OTHER_END_ACTUAL_SIGNED_HEIGHT_GLOBAL_GERM_R3
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [TopologicalSpace E]
namespace ClassificationInput

/-- A true defining covector's zero set is transported to one
ambient continuous function. Its local zeros retain the permanent
registration in the original stationary sweep, not just the
differential of the written graph. -/
theorem other_end_actual_extend_written_height_keeps_original_stationary_zero_germ
    (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (K : Set H.outside) (c : E → SpaceTimeModel) (x : E)
    (hc : c x = extChartAt STModel p p)
    (ρ : SpaceTimeModel → ℝ) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (h₀ : c x ∈ U) (hρ : ContinuousOn ρ U)
    (hRange : ∀ O ∈ 𝓝 x, ∀ᶠ q in 𝓝 (c x), ρ q = 0 → q ∈ c '' O)
    (hReg : ∀ᶠ y in 𝓝 x, ∃ z ∈ K, ∃ s : ℝ,
      (extChartAt STModel p).symm (c y) = H.flow.eval s z.val) :
    ∃ f : M → ℝ, Continuous f ∧ f =ᶠ[𝓝 p] ρ ∘ extChartAt STModel p ∧
      ∀ᶠ q in 𝓝 p, f q = 0 → ∃ z ∈ K, ∃ s : ℝ, q = H.flow.eval s z.val := by
  let e := extChartAt STModel p
  let O := e.source ∩ e ⁻¹' U
  have hSrc : p ∈ e.source := mem_extChartAt_source p
  have hp : p ∈ O := by
    refine ⟨hSrc,?_⟩
    change e p ∈ U
    change c x = e p at hc
    rw [←hc]
    exact h₀
  have hOpen : IsOpen O :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hU
  have hLoc : ContinuousOn (ρ ∘ e) O :=
    hρ.comp ((continuousOn_extChartAt p).mono inter_subset_left) (fun _ h => h.2)
  obtain ⟨C,hC,hCp,hCO⟩ := other_end_actual_ambient_compact_neighborhood_in_original_open p O hOpen hp
  obtain ⟨f,hf,hEq⟩ := H.other_end_actual_signed_height_global_continuous_same_germ
    p C O hC hCp hOpen hCO (ρ ∘ e) hLoc
  let V := {y : E | ∃ z ∈ K, ∃ s : ℝ, e.symm (c y) = H.flow.eval s z.val}
  have hV : V ∈ 𝓝 x := hReg
  have hT : Tendsto e (𝓝 p) (𝓝 (c x)) :=
    hc.symm ▸ ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hSrc)).tendsto
  refine ⟨f,hf,hEq,?_⟩
  filter_upwards [hEq,hT.eventually (hRange V hV),
    (isOpen_extChartAt_source p).eventually_mem hSrc] with q h hLift hq
  intro hzero
  have hz : ρ (e q) = 0 := h.symm.trans hzero
  obtain ⟨y,hy,he⟩ := hLift hz
  obtain ⟨z,hz,s,hs⟩ := hy
  exact ⟨z,hz,s,(e.left_inv hq).symm.trans ((congrArg e.symm he).symm.trans hs)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_extend_written_height_keeps_original_stationary_zero_germ
