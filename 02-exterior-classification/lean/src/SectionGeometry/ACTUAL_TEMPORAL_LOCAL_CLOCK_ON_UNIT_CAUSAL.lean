import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A local affine clock evaluated on the actual unit sphere
has a strictly positive minimum on the causal cone, using the
closed inequality in the time orientation. Null vectors do not
drop out as the widened cones shrink to the original one. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

theorem actualS1_same_written_clock_has_uniform_margin_on_original_unit_cone
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel→SpaceTimeModel}
    (L : ChartCone G O V) (x : SpaceTimeModel) (X : x∈O) :
    ∃ c>0,∀ u : SpaceTimeModel,‖u‖=1→
      chartB G x u u≤0→ chartB G x u (V x)≤0→
      c≤ -chartB G x u (V x) := by
  let B := chartB G x
  let A := {u : SpaceTimeModel | B u u≤0}
  let T := {u : SpaceTimeModel | B u (V x)≤0}
  let K := sphere (0:SpaceTimeModel) 1∩A∩T
  have Ac : IsClosed A := isClosed_le (B.continuous.clm_apply continuous_id) continuous_const
  have Tc : IsClosed T := isClosed_le (B.continuous.clm_apply continuous_const) continuous_const
  have Kc : IsCompact K := ((isCompact_sphere _ _).inter_right Ac).inter_right Tc
  have W (u : SpaceTimeModel) (U : u∈K) : 0< -B u (V x) := by
    have N : u≠0 := by
      have B0 : ‖u‖=1 := by
        simpa only [mem_sphere,dist_eq_norm,sub_zero] using U.1.1
      intro E
      rw [E,norm_zero] at B0
      exact zero_ne_one B0
    exact neg_pos.mpr (lt_of_le_of_ne U.2 (L.pair_ne_zero X N U.1.2 (L.time x X)))
  by_cases H : K.Nonempty
  · let h := fun u=> -B u (V x)
    obtain ⟨u,U,M⟩ := Kc.exists_isMinOn H
      (B.continuous.clm_apply continuous_const).neg.continuousOn
    refine ⟨h u,W u U,?_⟩
    intro w Wn Wc Wf
    have WK : w∈K := ⟨⟨by simpa only [mem_sphere,dist_eq_norm,sub_zero] using Wn,Wc⟩,Wf⟩
    exact M WK
  · refine ⟨1,zero_lt_one,?_⟩
    intro w Wn Wc Wf
    exact (H ⟨w,⟨⟨by simpa only [mem_sphere,dist_eq_norm,sub_zero] using Wn,Wc⟩,Wf⟩⟩).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_written_clock_has_uniform_margin_on_original_unit_cone