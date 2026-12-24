import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_COMMON_INTERVAL
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
/-- The single clock translation has derivative one. A Lipschitz estimate
is needed only on one neighborhood of the actual coincident state. -/
theorem horizon_actual_rebased_germs_of_two_smooth_autonomous_solution_orbits_agree_at_the_same_marked_state
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (G:X→X)
    (X₁ X₂:ℝ→X) (s t:ℝ) (h:X₁ s=X₂ t) (hC:ContDiffAt ℝ 1 G (X₁ s))
    (h₁:∀ᶠ u in 𝓝 s,HasDerivAt X₁ (G (X₁ u)) u)
    (h₂:∀ᶠ u in 𝓝 t,HasDerivAt X₂ (G (X₂ u)) u) :
    ∀ᶠ u in 𝓝 (0:ℝ),X₁ (s+u)=X₂ (t+u) := by
  obtain ⟨K,U,hU,hLip⟩:=hC.exists_lipschitzOnWith
  have hU₂:U∈𝓝 (X₂ t):=h ▸ hU
  have go (F:ℝ→X) (v:ℝ) (hV:U∈𝓝 (F v))
      (hD:∀ᶠ u in 𝓝 v,HasDerivAt F (G (F u)) u) :
      ∀ᶠ u in 𝓝 (0:ℝ),HasDerivAt (fun w:ℝ => F (v+w)) (G (F (v+u))) u ∧ F (v+u)∈U := by
    have ha : Tendsto (fun u:ℝ => v+u) (𝓝 0) (𝓝 v) := by
      have hh:Tendsto (fun u:ℝ => v+u) (𝓝 0) (𝓝 (v+0)):= (show ContinuousAt (fun u:ℝ => v+u) 0 from continuousAt_const.add continuousAt_id).tendsto
      simpa only [add_zero] using hh
    have hNear : ∀ᶠ u in 𝓝 v, F u∈U:=hD.self_of_nhds.continuousAt.tendsto hV
    filter_upwards [ha.eventually hD,ha.eventually hNear] with u hu hv
    have hA:HasDerivAt (fun w:ℝ => v+w) 1 u:=(hasDerivAt_id u).const_add v
    exact ⟨by simpa only [Function.comp_def,one_smul] using hu.scomp u hA,hv⟩
  have h0:(fun u:ℝ=>X₁ (s+u)) 0=(fun u:ℝ=>X₂ (t+u)) 0:=by simpa only [add_zero] using h
  exact ODE_solution_unique_of_eventually (v:=fun _ => G) (s:=fun _ => U)
    (Eventually.of_forall fun _ => hLip) (go X₁ s hU h₁) (go X₂ t hU₂ h₂) h0
end EMClassification
#print axioms EMClassification.horizon_actual_rebased_germs_of_two_smooth_autonomous_solution_orbits_agree_at_the_same_marked_state
