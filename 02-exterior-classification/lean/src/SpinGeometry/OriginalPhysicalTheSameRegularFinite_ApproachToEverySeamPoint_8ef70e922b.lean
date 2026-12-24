import C30RSeatSpin.OriginalPhysicalTheSamePhysicalDoubleInheritsItsSimplyConnectedChartsFromTheLiteralOriginalHalfAndTheTrueConvexLocalCrossings

/-! In the actual regular spatial chart the original half is the
positive side of its own linear normal row. Convexity suffices on
this chart: the positive side is connected and each point of the true
seam is approached from it. No complete round chart is introduced. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinEnd
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem the_actual_regular_finite_chart_has_a_connected_positive_part_and_its_zero_normal_points_are_in_the_original_closure
    {X : Type*} [TopologicalSpace X] (K : OpenPartialHomeomorph X SpaceModel)
    (U : Set X) (ℓ : SpaceModel→L[ℝ]ℝ) (v : SpaceModel) (one : ℓ v=1)
    (cv : Convex ℝ K.target)
    (pos : ∀p∈K.source,p∈U ↔ 0<ℓ (K p)) :
    IsPreconnected (K.source∩U) ∧
    ∀p∈K.source,ℓ (K p)=0 → p∈closure U ∧ (K.source∩U).Nonempty := by
  let H := {y : SpaceModel | 0<ℓ y}
  have hc : Convex ℝ H := by
    intro x hx y hy a b ha hb total
    change 0<ℓ (a • x+b • y)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have x0 : 0<ℓ x := hx
    have y0 : 0<ℓ y := hy
    by_cases ap : a=0
    · have bp : 0<b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha x0.le) (mul_pos bp y0)
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ap)) x0)
        (mul_nonneg hb y0.le)
  have im : K.symm '' (K.target∩H)=K.source∩U := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hp := K.map_target hy.1
      refine ⟨hp,(pos _ hp).mpr ?_⟩
      rw [K.right_inv hy.1]
      exact hy.2
    · rintro ⟨hp,hu⟩
      exact ⟨K p,⟨K.map_source hp,(pos p hp).mp hu⟩,K.left_inv hp⟩
  refine ⟨?_,?_⟩
  · rw [←im]
    exact (cv.inter hc).isPreconnected.image _ (K.symm.continuousOn.mono inter_subset_left)
  intro p hp zero
  have close : p∈closure U := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    let f (t : ℝ) : SpaceModel := K p+t • v
    have f0 : f 0=K p := by simp [f]
    have fc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : f 0∈K.target := f0.symm ▸ K.map_source hp
    have T : ∀ᶠ t in 𝓝 (0:ℝ),f t∈K.target :=
      fc.continuousAt.tendsto.eventually (K.open_target.mem_nhds h0)
    have fw : ContinuousAt (K.symm ∘ f) 0 :=
      (K.symm.continuousOn.continuousAt (K.open_target.mem_nhds h0)).comp fc.continuousAt
    have F0 : (K.symm ∘ f) 0=p := by
      change K.symm (f 0)=p
      rw [f0,K.left_inv hp]
    have w : ∀ᶠ t in 𝓝 (0:ℝ),(K.symm ∘ f) t∈W :=
      fw.tendsto.eventually (F0.symm ▸ hW)
    obtain ⟨e,ep,eb⟩ := Metric.mem_nhds_iff.mp (T.and w)
    have te : e/2∈Metric.ball (0:ℝ) e := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
      linarith
    obtain ⟨tgt,ww⟩ := eb te
    have ps := K.map_target tgt
    refine ⟨K.symm (f (e/2)),ww,(pos _ ps).mpr ?_⟩
    rw [K.right_inv tgt]
    change 0<ℓ (K p+(e/2) • v)
    rw [map_add,zero,map_smul,one,zero_add,smul_eq_mul,mul_one]
    linarith
  refine ⟨close,?_⟩
  exact mem_closure_iff_nhds.mp close _ (K.open_source.mem_nhds hp)

#print axioms the_actual_regular_finite_chart_has_a_connected_positive_part_and_its_zero_normal_points_are_in_the_original_closure
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
