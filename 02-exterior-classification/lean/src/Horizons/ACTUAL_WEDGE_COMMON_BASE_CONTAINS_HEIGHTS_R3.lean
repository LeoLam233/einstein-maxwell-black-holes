import TOD6_HORIZON_ACTUAL_FIXED_CONE_BOUNDARY_GRAPH

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Both original heights and the intervening midpoint stay in the
same physical open chart after shrinking only the base radius. -/
theorem horizon_wedge_common_base_keeps_both_heights_and_midpoint
    (U : Set (SpaceModel × ℝ)) (hU : IsOpen U) (h0 : (0:SpaceModel × ℝ) ∈ U)
    (bPlus bMinus : SpaceModel → ℝ)
    (hPlus : ContinuousAt bPlus 0) (hMinus : ContinuousAt bMinus 0)
    (hPlus0 : bPlus 0 = 0) (hMinus0 : bMinus 0 = 0) :
    ∃ r > (0:ℝ), ∀ x ∈ ball (0:SpaceModel) r,
      (x,bPlus x) ∈ U ∧ (x,bMinus x) ∈ U ∧ (x,(bMinus x+bPlus x)/2) ∈ U := by
  have hCPlus : Tendsto (fun x => (x,bPlus x)) (𝓝 0) (𝓝 ((0,0):SpaceModel × ℝ)) := by
    simpa only [id_eq,hPlus0] using tendsto_id.prodMk_nhds hPlus.tendsto
  have hCMinus : Tendsto (fun x => (x,bMinus x)) (𝓝 0) (𝓝 ((0,0):SpaceModel × ℝ)) := by
    simpa only [id_eq,hMinus0] using tendsto_id.prodMk_nhds hMinus.tendsto
  have hC₀ : ContinuousAt (fun x => (bMinus x+bPlus x)/2) 0 :=
    (hMinus.add hPlus).div_const 2
  have hCm : Tendsto (fun x => (x,(bMinus x+bPlus x)/2)) (𝓝 0) (𝓝 ((0,0):SpaceModel × ℝ)) := by
    simpa only [id_eq,hMinus0,hPlus0,zero_add,zero_div] using tendsto_id.prodMk_nhds hC₀.tendsto
  have hN := ((hCPlus.eventually (hU.mem_nhds h0)).and ((hCMinus.eventually (hU.mem_nhds h0)).and
    (hCm.eventually (hU.mem_nhds h0))))
  exact Metric.mem_nhds_iff.mp hN

end
end EMClassification
#print axioms EMClassification.horizon_wedge_common_base_keeps_both_heights_and_midpoint
