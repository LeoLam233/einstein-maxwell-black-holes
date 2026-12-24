import TOD4_GRAPH_LAPSE_CLUSTER_SEQUENCE_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! The limiting zero-lapse graph contains the same short original
stationary orbit, not a new curve. The scalar defining residual of
that orbit satisfies a local homogeneous inequality, and a single
short interval maximum forces its exact vanishing. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

theorem actualGraph_short_orbit_residual_vanishes
    (ρ r : ℝ→ℝ) (ε K : ℝ) (e : 0<ε) (K₀ : 0≤K) (short : K*ε<1)
    (start : ρ 0=0)
    (d : ∀ t∈Icc (-ε) ε,HasDerivAt ρ (r t) t)
    (hom : ∀ t∈Icc (-ε) ε,|r t|≤K*|ρ t|) :
    ∀ t∈Icc (-ε) ε,ρ t=0 := by
  let O := Icc (-ε) ε
  have zO : (0:ℝ)∈O := ⟨by linarith only [e],e.le⟩
  have C : ContinuousOn (fun t=>|ρ t|) O := fun t ht=>(d t ht).continuousAt.abs.continuousWithinAt
  obtain ⟨s,hs,M⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zO⟩ C
  let m := |ρ s|
  have m₀ : 0≤m := abs_nonneg _
  have b (t : ℝ) (ht : t∈O) : ‖fderiv ℝ ρ t‖≤K*m := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K₀ m₀)
    intro v
    rw [(d t ht).hasFDerivAt.fderiv]
    change ‖v*r t‖≤K*m*‖v‖
    rw [norm_mul,Real.norm_eq_abs (r t),mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right ((hom t ht).trans (mul_le_mul_of_nonneg_left (M ht) K₀)) (norm_nonneg _)
  have c (t : ℝ) (ht : t∈O) : |ρ t|≤K*m*ε := by
    have z := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy=>(d y hy).differentiableAt)
      b (convex_Icc (-ε) ε) zO ht
    rw [start,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at z
    exact z.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg K₀ m₀))
  have mi : m≤(K*ε)*m := (c s hs).trans_eq (by ring)
  have z : m=0 := by
    by_contra H
    have M0 : 0<m := lt_of_le_of_ne m₀ (Ne.symm H)
    exact (not_lt_of_ge mi) (by simpa only [one_mul] using mul_lt_mul_of_pos_right short M0)
  intro t ht
  exact abs_eq_zero.mp (le_antisymm ((M ht).trans_eq z) (abs_nonneg _))

theorem actualGraph_actual_lifted_orbit_defining_derivative
    (w : SpaceModel→ℝ) (p : ℝ→ℝ×SpaceModel) (T : ℝ×SpaceModel→ℝ×SpaceModel) (s : ℝ)
    (dp : HasDerivAt p (T (p s)) s) (wD : DifferentiableAt ℝ w (p s).2) :
    HasDerivAt (fun t=>(p t).1-w (p t).2)
      ((T (p s)).1-(fderiv ℝ w (p s).2) (T (p s)).2) s := by
  have a := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.comp_hasDerivAt s dp
  have b := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt.comp_hasDerivAt s dp
  exact a.sub (wD.hasFDerivAt.comp_hasDerivAt s b)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_short_orbit_residual_vanishes
#print axioms EMClassification.Tod4.actualGraph_actual_lifted_orbit_defining_derivative
