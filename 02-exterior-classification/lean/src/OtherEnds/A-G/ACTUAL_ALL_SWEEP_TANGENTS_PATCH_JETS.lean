import TOD6_OTHER_END_ACTUAL_STATIONARY_PATCH_CUT_JET_WITNESS
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- Every direction of the exact written sweep gives a physical lifted
first variation through its same stationary-patch label. Conversely no
unregistered ambient perturbation is used by the no-corner test. -/
theorem other_end_actual_all_sweep_tangents_produce_same_patch_jets
    {q : actualPathClassCover o} (D : H.NormalStation o) (hq : q ∈ D.site)
    (K : Set H.outside) (e : M) (c : E → SpaceTimeModel) (z : E)
    (hc : ContDiffAt ℝ ∞ c z)
    (hSrc : H.coverPoint o q ∈ (extChartAt STModel e).source)
    (hEq : c z = extChartAt STModel e (H.coverPoint o q))
    (hP : ∀ᶠ y in 𝓝 z, ∃ p ∈ K, ∃ s : ℝ,
      (extChartAt STModel e).symm (c y) = H.flow.eval s p.val) :
    ∀ w : E, ∃ b : ℝ → actualPathClassCover o,
      H.CoverJet o q (chartBackward e (H.coverPoint o q) (fderiv ℝ c z w)) b ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ p ∈ K, ∃ s : ℝ, H.coverPoint o (b t) = H.flow.eval s p.val := by
  intro w
  let a := fun t : ℝ => z+t • w
  have ha₀ : a 0 = z := by simp [a]
  have ha : HasDerivAt a w 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const w
    simpa only [id_eq,one_smul] using h.const_add z
  have hd : HasFDerivAt c (fderiv ℝ c z) (a 0) :=
    ha₀.symm ▸ (hc.differentiableAt (by simp)).hasFDerivAt
  have hJet : HasDerivAt (c ∘ a) (fderiv ℝ c z w) 0 := hd.comp_hasDerivAt 0 ha
  have hTgt : (c ∘ a) 0 ∈ (extChartAt STModel e).target := by
    change c (a 0) ∈ _
    rw [ha₀,hEq]
    exact (extChartAt STModel e).map_source hSrc
  obtain ⟨hDiff,hVel⟩ := inverseChart_velocity e hJet hTgt
  let f := (extChartAt STModel e).symm ∘ c ∘ a
  have hInit : f 0 = H.coverPoint o q := by
    change (extChartAt STModel e).symm (c (a 0)) = _
    rw [ha₀,hEq,(extChartAt STModel e).left_inv hSrc]
  have hVelocity : velocity f 0 = chartBackward e (H.coverPoint o q) (fderiv ℝ c z w) := by
    change velocity ((extChartAt STModel e).symm ∘ (c ∘ a)) 0 = _
    rw [hVel]
    change mfderiv STModel STModel (extChartAt STModel e).symm (c (a 0)) (fderiv ℝ c z w) = _
    rw [ha₀,hEq]
    rfl
  have hLim : Tendsto a (𝓝 0) (𝓝 z) := ha₀ ▸ ha.continuousAt.tendsto
  exact other_end_actual_stationary_patch_first_jet_has_same_cover_witness
    D hq K f hInit hDiff _ hVelocity (hLim.eventually hP)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_sweep_tangents_produce_same_patch_jets