import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.NormalStation
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}
  {x : actualPathClassCover o}

/-- Lift the chosen true physical path germ, retaining its actual
pointwise values in the original stationary spacelike sweep. This
does not choose a different variation with the same first jet. -/
theorem other_end_actual_lift_first_preserves_projected_path
    (D : H.NormalStation o) (hx : x ∈ D.site) (c : ℝ → M)
    (h0 : c 0 = H.coverPoint o x) (hd : MDifferentiableAt RModel STModel c 0) :
    ∃ b : ℝ → actualPathClassCover o, H.CoverJet o x (velocity c 0) b ∧
      H.coverPoint o ∘ b =ᶠ[𝓝 0] c := by
  let v := D.chart ∘ c
  have hv₀ : v 0 = D.coord x := congrArg D.chart h0
  have hSrc : c 0 ∈ D.chart.source := h0.symm ▸ D.at_source hx
  have hv : ContinuousAt v 0 := ((continuousOn_extChartAt D.center).continuousAt
    ((isOpen_extChartAt_source D.center).mem_nhds hSrc)).comp hd.continuousAt
  have hV : v 0 ∈ D.O := hv₀.symm ▸ D.B.point_mem (D.point hx)
  let b := D.lift ∘ v
  have hB : b 0 = x := by change D.lift (v 0) = x; rw [hv₀]; exact D.back x hx
  have hC : ContinuousAt b 0 := (D.cont.continuousAt (D.openO.mem_nhds hV)).comp hv
  have hEq : H.coverPoint o ∘ b =ᶠ[𝓝 0] c := by
    filter_upwards [hv.eventually (D.openO.eventually_mem hV),
      hd.continuousAt.eventually ((isOpen_extChartAt_source D.center).eventually_mem hSrc)]
      with t ht hs
    exact (D.project _ ht).trans (D.chart.left_inv hs)
  exact ⟨b,CoverJet.of_projected hB hC c hEq hd rfl,hEq⟩

end ClassificationInput.NormalStation
end
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalStation.other_end_actual_lift_first_preserves_projected_path