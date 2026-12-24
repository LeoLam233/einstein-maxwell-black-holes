import RAY_ACTUAL_REVERSE_TIME_FLIGHT

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem exists_shortPastFlight (v : M × SpaceTimeModel) :
    ∃ r > 0, ∃ u, H.Flight r u v := by
  let p := v.1
  let x := (phaseIn p v).1
  let O := (extChartAt STModel p).target
  have hp : v.1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hx : x ∈ O := (extChartAt STModel p).map_source hp
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O
    (isOpen_extChartAt_target p) (Subset.refl _) x hx
  have hzero : geodesicStateScale (-(0:ℝ)) (phaseIn p v) ∈ A.domain := by
    simp only [neg_zero,geodesicStateScale_apply,zero_smul]
    exact A.domain_mem
  have hc : Continuous (fun r : ℝ => geodesicStateScale (-r) (phaseIn p v)) := by
    change Continuous (fun r : ℝ => (x,(-r) • (phaseIn p v).2))
    exact continuous_const.prodMk (continuous_neg.smul continuous_const)
  have hm := hc.continuousAt.eventually (A.domain_open.eventually_mem hzero)
  have hm' : ∀ᶠ r in 𝓝[>] (0:ℝ), geodesicStateScale (-r) (phaseIn p v) ∈ A.domain :=
    eventually_nhdsWithin_of_eventually_nhds hm
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hd⟩ := (Filter.Eventually.and hpos hm').exists
  have h := reverseAt_flight (H:=H) (q:=(r, phaseIn p v)) A ⟨hr,hd⟩ (Subset.refl _)
  rw [show (r,phaseIn p v).2 = phaseIn p v from rfl, phaseOut_in _ hp] at h
  exact ⟨r,hr,_,h⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.exists_shortPastFlight
