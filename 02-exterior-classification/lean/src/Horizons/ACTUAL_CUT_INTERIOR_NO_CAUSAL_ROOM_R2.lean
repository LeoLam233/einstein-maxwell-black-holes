import TOD6_HORIZON_ACTUAL_CUT_INTERIOR_NO_CAUSAL_TRACE_R2
import TOD6_HORIZON_ACTUAL_CUT_SPACELIKE_CHART_VARIATION_R5

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A real open normal room about the actual cut point. Any
nonconstant original causal arc of the cut closure ending at
this point is excluded by variation along the full original cut. -/
theorem ClassificationInput.original_cut_actual_interior_no_causal_arrival_room
    (H : ClassificationInput (M:=M) (S:=S)) (x : S) :
    let p := H.cut.inclusion x
    ∃ N : Set M, IsOpen N ∧ p ∈ N ∧
      ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → MapsTo c (Icc a b) N →
        ContinuousOn c (Icc a b) →
        (∀ t ∈ Ioo a b, MDifferentiableAt RModel STModel c t ∧
          FutureCausal H.g H.timeDirection (c t) (velocity c t)) →
        c a ∈ closure (range H.cut.inclusion) → c b = p → c a = p := by
  dsimp only
  let p := H.cut.inclusion x
  let e := extChartAt STModel p
  let z := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have ho : IsOpen e.target := isOpen_extChartAt_target p
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target ho
    (Subset.refl _) z (e.map_source hp)
  obtain ⟨B⟩ := A.normalBox_exists
  have C : ChartCone (coordTensor H.g p) e.target (writtenTime H.timeDirection p) :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction
      p (Subset.refl _)
  let N := e.source ∩ e ⁻¹' Metric.ball z B.r
  have hN : IsOpen N := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  refine ⟨N,hN,⟨hp,Metric.mem_ball_self B.r_pos⟩,?_⟩
  intro c a b hab hm hc hv hAa hBp
  by_contra hNe
  have ha := hm (left_mem_Icc.mpr hab)
  have hb := hm (right_mem_Icc.mpr hab)
  have hA' : e.symm (e (c a)) = c a := e.left_inv ha.1
  have hB' : e.symm (e (c b)) = c b := e.left_inv hb.1
  have hC := actualChartCausalTrace H.g H.timeDirection p _ c a b hm hc hv
  have hxy : e (c a) ≠ e (c b) := by
    intro he
    exact hNe ((hA'.symm.trans (congrArg e.symm he)).trans (hB'.trans hBp))
  obtain ⟨f,J,hf0,hf,hCut,hPos⟩ := H.original_cut_actual_chart_spacelike_variation x
  have hEnd : c b ∈ closure (range H.cut.inclusion) := subset_closure ⟨x,hBp.symm⟩
  have hF : f 0 = (e ∘ c) b := hf0.trans (congrArg e hBp).symm
  exact H.original_cut_closure_no_causal_trace_into_actual_interior p (Subset.refl _)
    B C (e ∘ c) hab hC hxy (hA'.symm ▸ hAa) (hB'.symm ▸ hEnd) f J hf hF hCut hPos

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_actual_interior_no_causal_arrival_room
