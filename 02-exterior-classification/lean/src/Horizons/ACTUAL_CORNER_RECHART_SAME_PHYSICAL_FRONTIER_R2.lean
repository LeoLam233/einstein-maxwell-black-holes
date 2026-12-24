import TOD6_HORIZON_ACTUAL_CORNER_RECHART_PHYSICAL_DEFINING_R4
import TOD6_HORIZON_ACTUAL_PHYSICAL_GRAPH_FRONTIER_GERM_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Change old ordinary horizon charts with the original chart map;
the new zero germ is exactly the old physical HplusClosed. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_rechosen_affine_defining_frontier
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (c : SpaceModel × ℝ) :
    ∀ᶠ y in 𝓝 c, D.definingInActualTimelikeAffine q L c y = 0 ↔
      (extChartAt STModel q).symm (extChartAt STModel q p+L (y-c)) ∈ H.HplusClosed := by
  let ep := extChartAt STModel p
  let eq := extChartAt STModel q
  let J := fluxBoxFrame 1 (by norm_num)
  let a : SpaceModel × ℝ → SpaceTimeModel := fun y => eq p+L (y-c)
  let Ψ := eq.symm ∘ a
  let u := fun y => D.L.symm (H.rechart q p (a y)-ep p)
  have ha : a c = eq p := by simp [a]
  have hΨc : Ψ c = p := by
    change eq.symm (a c) = p
    rw [ha,eq.left_inv hq]
  have haC : ContinuousAt a c :=
    (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousAt
  have haT : ∀ᶠ y in 𝓝 c, a y ∈ eq.target := by
    exact haC.eventually ((isOpen_extChartAt_target q).eventually_mem (ha.symm ▸ eq.map_source hq))
  have hΨC : ContinuousAt Ψ c := by
    have He : ContinuousAt eq.symm (a c) := by
      rw [ha]
      exact (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds (eq.map_source hq))
    exact He.comp haC
  have hOld : ∀ᶠ y in 𝓝 c, Ψ y ∈ ep.source :=
    hΨC.eventually ((isOpen_extChartAt_source p).eventually_mem (hΨc.symm ▸ mem_extChartAt_source p))
  have hEq : (H.rechart q p ∘ a) =ᶠ[𝓝 c] (ep ∘ Ψ) := by
    filter_upwards [haT] with y hy
    have h := H.rechart_val (eq.map_target hy) p
    change H.rechart q p (eq (eq.symm (a y))) = ep (eq.symm (a y)) at h
    rw [eq.right_inv hy] at h
    exact h
  have hR : ContinuousAt (H.rechart q p ∘ a) c := by
    have hE : ContinuousAt ep (Ψ c) := by
      rw [hΨc]
      exact (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
    exact (hE.comp hΨC).congr_of_eventuallyEq hEq
  have hu : ContinuousAt u c :=
    D.L.symm.continuous.continuousAt.comp (hR.sub continuousAt_const)
  have hu₀ : u c = 0 := by
    change D.L.symm (H.rechart q p (a c)-ep p) = 0
    rw [ha,H.rechart_val hq p,sub_self,map_zero]
  have ht : Tendsto (J.symm ∘ u) (𝓝 c) (𝓝 0) := by
    have h := (J.symm.continuous.continuousAt.comp hu).tendsto
    simpa only [Function.comp_apply,hu₀,map_zero] using h
  filter_upwards [hOld,hEq,ht.eventually D.actual_closed_horizon_same_graph_frontier] with y hy hEqy hF
  have hRep : ep.symm (ep p + D.L (J (J.symm (u y)))) = Ψ y := by
    rw [J.apply_symm_apply]
    change ep.symm (ep p + D.L (D.L.symm (H.rechart q p (a y)-ep p))) = Ψ y
    rw [D.L.apply_symm_apply]
    have hAdd : ep p + (H.rechart q p (a y)-ep p) = H.rechart q p (a y) := by abel
    rw [hAdd]
    change H.rechart q p (a y) = ep (Ψ y) at hEqy
    rw [hEqy,ep.left_inv hy]
  change ep.symm (ep p + D.L (J (J.symm (u y)))) ∈ H.HplusClosed ↔
    (J.symm (u y)).1 = D.b (J.symm (u y)).2 at hF
  rw [hRep] at hF
  obtain ⟨h₁,h₂⟩ := nullArea_fluxBoxFrame_one_coords (J.symm (u y)).1 (J.symm (u y)).2
  change (J (J.symm (u y))) 0 = (J.symm (u y)).1 at h₁
  change nullAreaGraphProjection (J (J.symm (u y))) = (J.symm (u y)).2 at h₂
  rw [J.apply_symm_apply] at h₁ h₂
  change (u y) 0 - D.b (nullAreaGraphProjection (u y)) = 0 ↔ Ψ y ∈ H.HplusClosed
  rw [sub_eq_zero,h₁,h₂]
  exact hF.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_rechosen_affine_defining_frontier
