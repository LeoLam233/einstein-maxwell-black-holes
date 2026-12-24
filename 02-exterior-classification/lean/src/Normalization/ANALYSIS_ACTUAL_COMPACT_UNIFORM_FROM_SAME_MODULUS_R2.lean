import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite compact nets for the very same functions with a common
modulus. This fills the uniform stage between pointwise actual
compensated Hessian convergence and the derivative limit theorem. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_same_uniform_modulus_compact_limit
    {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (u:ℕ→X→Y) (v:X→Y)
    (L:∀x,Tendsto (fun n=>u n x) atTop (𝓝 (v x)))
    (H:∀ ε>0,∃ r>0,∀ x y,dist x y<r→∀n,dist (u n x) (u n y)≤ε)
    (S:Set X) (K:IsCompact S) : TendstoUniformlyOn u v atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E
  obtain ⟨r,r0,h⟩ := H (ε/4) (by positivity)
  have h' (x y:X) (T:dist x y<r) : dist (v x) (v y)≤ε/4 :=
    le_of_tendsto ((L x).dist (L y)) (Eventually.of_forall (h x y T))
  obtain ⟨F,fin,net⟩ := Metric.totallyBounded_iff.mp K.totallyBounded r r0
  -- Combine finitely many evaluations at net points, then take the
  -- same comparison radius for the two remaining sides.
  classical
  have Ept (y:X) : ∀ᶠ n in atTop,dist (v y) (u n y)<ε/4 := by
    have t := Metric.tendsto_nhds.1 (L y) (ε/4) (by positivity)
    exact t.mono (fun n h=>by rwa [dist_comm])
  have EF : ∀ᶠ n in atTop,∀ y∈F,dist (v y) (u n y)<ε/4 := by
    simpa only [Set.Finite.mem_toFinset] using
      ((Filter.eventually_all_finset fin.toFinset).2 (fun y (_:y∈fin.toFinset)=>Ept y))
  filter_upwards [EF] with n en x hx
  obtain ⟨y,yF,xy⟩ : ∃ y∈F,dist x y<r := by simpa only [mem_iUnion,mem_ball,exists_prop] using net hx
  have H1 := h' x y xy
  have H2 := en y yF
  have H3 := h y x (by rwa [dist_comm]) n
  have J1 := dist_triangle (v x) (v y) (u n x)
  have J2 := dist_triangle (v y) (u n y) (u n x)
  linarith only [H1,H2,H3,J1,J2,E]

theorem norm_actual_same_modulus_tendstoLocallyUniformly
    {X Y:Type*} [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y]
    (u:ℕ→X→Y) (v:X→Y)
    (L:∀x,Tendsto (fun n=>u n x) atTop (𝓝 (v x)))
    (H:∀ ε>0,∃ r>0,∀ x y,dist x y<r→∀n,dist (u n x) (u n y)≤ε) :
    TendstoLocallyUniformlyOn u v atTop univ := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x _
  refine ⟨closedBall x 1,?_ ,norm_actual_same_uniform_modulus_compact_limit u v L H _
    (isCompact_closedBall x 1)⟩
  simpa only [nhdsWithin_univ] using closedBall_mem_nhds x (by norm_num : 0<(1:ℝ))

end
end EMClassification
#print axioms EMClassification.norm_actual_same_uniform_modulus_compact_limit
#print axioms EMClassification.norm_actual_same_modulus_tendstoLocallyUniformly
