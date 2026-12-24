import TOD6_HORIZON_ACTUAL_UNIT_NULL_LOCAL_TWO_SIDED_UNIQUENESS

open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Two inward arcs through one original label may use different
smooth extensions on the unphysical side. A common real derivative
on the positive half-clock suffices for equality there; no
compatibility for t<0 is used. -/
theorem actualS1_same_native_inward_extensions_agree_on_a_positive_initial_clock
    (W : SpaceTimeModel→SpaceTimeModel) (f g : ℝ→SpaceTimeModel)
    (r : ℝ) (r0 : 0<r) (init : f 0=g 0) (Ws : ContDiffAt ℝ 1 W (f 0))
    (fc : ContinuousWithinAt f (Icc (0:ℝ) r) 0) (gc : ContinuousWithinAt g (Icc (0:ℝ) r) 0)
    (fD : ∀ t∈Icc (0:ℝ) r,HasDerivAt f (W (f t)) t)
    (gD : ∀ t∈Icc (0:ℝ) r,HasDerivAt g (W (g t)) t) :
    ∃ δ>0,δ≤r∧EqOn f g (Icc (0:ℝ) δ) := by
  obtain ⟨K,U,UN,hLip⟩ := Ws.exists_lipschitzOnWith
  have qU : U∈𝓝 (g 0) := by rwa [←init]
  have near : ∀ᶠ t in 𝓝[Icc (0:ℝ) r] (0:ℝ),f t∈U∧g t∈U :=
    (fc.tendsto.eventually UN).and (gc.tendsto.eventually qU)
  obtain ⟨A,AN,H⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  obtain ⟨d,d0,D⟩ := Metric.nhds_basis_closedBall.mem_iff.mp AN
  let δ := min d r
  have δ0 : 0<δ := lt_min d0 r0
  have inc : Icc (0:ℝ) δ⊆Icc (0:ℝ) r := Icc_subset_Icc_right (min_le_right _ _)
  have part (t : ℝ) (T : t∈Icc (0:ℝ) δ) : f t∈U∧g t∈U := by
    have ball : t∈closedBall (0:ℝ) d := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg T.1]
      exact T.2.trans (min_le_left _ _)
    exact H ⟨D ball,inc T⟩
  refine ⟨δ,δ0,min_le_right _ _,?_⟩
  exact horizon_actual_null_chart_ODE_agree_from_interior W U K hLip f g ⟨le_rfl,δ0.le⟩
    (fun t T=>⟨(part t T).1,fD t (inc T)⟩) (fun t T=>⟨(part t T).2,gD t (inc T)⟩) init

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_inward_extensions_agree_on_a_positive_initial_clock
