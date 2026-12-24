import integration_tod3.RecoveryActualGloballyFixedEqualityBranch
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_MAXWELL_CURRENT_AS_THE_NATIVE_GRADIENT_AND_ITS_TRUE_POSITIVE_INVERSE_GRAM_CONTROL_THE_LOGARITHMIC_ENERGY_BY_FOUR_TIMES_THE_ORIGINAL_CUTOFF_CAPACITY_M116
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology BigOperators ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

theorem kn_actual_on_the_same_connected_physical_section_one_inward_sequence_along_which_the_actual_lapse_tends_to_zero_and_the_two_genuine_scalar_equations_fix_a_single_positive_logarithmic_branch_in_every_original_chart
    {Y:Type*} [TopologicalSpace Y] (conn:IsPreconnected (Set.univ:Set Y)) (A:ActualSpatialMetricAtlas Y)
    (p N:Y→ℝ) (ps:restActualSpatialWrittenSmooth A p)
    (E:Y→SpaceModel→SpaceModel→L[ℝ]ℝ)
    (pj:∀q y,y∈(A.chart q).target→HasFDerivAt (p ∘ (A.chart q).symm) (N ((A.chart q).symm y) • E q y) y)
    (nj:∀q y,y∈(A.chart q).target→HasFDerivAt (N ∘ (A.chart q).symm) (p ((A.chart q).symm y) • E q y) y)
    (np:∀x,0<N x) (inner:ℕ→Y) (trace:Tendsto (N ∘ inner) atTop (𝓝 0)) (far:∃x,0<p x):
    ∃d:ℝ,0≤d ∧ (∀x,(p x)^2-(N x)^2=d^2 ∧ 0<p x) ∧
      ∀q y,y∈(A.chart q).target→HasFDerivAt ((fun x=>Real.log (p x+N x)) ∘ (A.chart q).symm) (E q y) y:=by
  obtain ⟨x₀,px₀⟩:=far
  let K:ℝ:=(p x₀)^2-(N x₀)^2
  let G:=fun x=>(p x)^2-(N x)^2
  have dG(q:Y)(y:SpaceModel)(hy:y∈A.halfWrittenTarget Set.univ q):HasFDerivAt (G∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) y:=by
    have P:=pj q y hy.1
    have L:=nj q y hy.1
    have H:=(P.mul P).sub (L.mul L)
    convert H using 1
    · ext z
      simp [G,pow_two]
    · ext z
      simp [smul_smul];ring
  have gap(x:Y):(p x)^2-(N x)^2=K:=
    actual_written_zero_derivative_is_one_constant_on_connected_original_side A Set.univ isOpen_univ conn G dG x (mem_univ x) x₀ (mem_univ x₀)
  have pc:=kn_actual_one_real_native_chart_smooth_scalar_is_globally_continuous_in_the_original_topology A p ps
  obtain ⟨d,non,values⟩:=actual_fixed_equality_branch_is_nonnegative_and_positive_p Set.univ conn p N pc.continuousOn (fun x _=>np x) x₀ (mem_univ x₀) px₀ (fun x _=>gap x) inner (fun _=>mem_univ _) trace
  have pp(x:Y):0<p x:=(values x (mem_univ x)).2.1
  refine ⟨d,non,fun x=>⟨(values x (mem_univ x)).1,pp x⟩,?_⟩
  intro q y hy
  let x:=(A.chart q).symm y
  have nz:(p x+N x)≠0:=(add_pos (pp x) (np x)).ne'
  have D:=((pj q y hy).add (nj q y hy)).log nz
  change HasFDerivAt ((fun x=>Real.log (p x+N x)) ∘ (A.chart q).symm)
      ((p x+N x)⁻¹ • (N x • E q y + p x • E q y)) y at D
  rwa [←add_smul,add_comm (N x) (p x),smul_smul,inv_mul_cancel₀ nz,one_smul] at D
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_the_same_connected_physical_section_one_inward_sequence_along_which_the_actual_lapse_tends_to_zero_and_the_two_genuine_scalar_equations_fix_a_single_positive_logarithmic_branch_in_every_original_chart
