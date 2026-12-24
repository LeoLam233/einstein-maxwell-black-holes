import TOD6_HORIZON_ACTUAL_NORMAL_AC_TRACE

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A single actual Lipschitz causal segment retains a common
strictly smaller closed normal ball. The radius is derived from
the same continuous compact image, not an extra chart assumption. -/
theorem chart_lipschitz_causal_trace_from_actual_local_segment
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (z : SpaceTimeModel)
    (R a b : ℝ) (hR : 0 < R) (c : ℝ → SpaceTimeModel) (K : NNReal)
    (hL : LipschitzOnWith K c (Icc a b)) (hIn : MapsTo c (Icc a b) (ball z R))
    (hjet : ∀ᵐ t ∂volume, t ∈ Ioo a b → ∃ w, HasDerivAt c w t ∧ ChartCausal G V (c t) w) :
    ChartLipschitzCausalTrace G V z R c a b := by
  refine ⟨⟨K,hL⟩,?_,hjet⟩
  by_cases hab : a ≤ b
  · have hD : ContinuousOn (fun t => dist (c t) z) (Icc a b) :=
      continuous_dist.comp_continuousOn (hL.continuousOn.prodMk continuousOn_const)
    obtain ⟨t,ht,hMax⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_isMaxOn
      ⟨a,le_rfl,hab⟩ hD
    refine ⟨dist (c t) z,mem_ball.mp (hIn ht),?_⟩
    exact fun s hs => mem_closedBall.mpr (hMax hs)
  · exact ⟨0,hR,fun _ hs => (hab (hs.1.trans hs.2)).elim⟩

end
end EMClassification
#print axioms EMClassification.chart_lipschitz_causal_trace_from_actual_local_segment
