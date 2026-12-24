import TOD6_HORIZON_GENERATOR_GLUE_COMPATIBLE_LIFTS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Fill precisely the one finite endpoint supplied by the actual
lift-length limit, without altering any earlier lifted value. -/
theorem horizon_generator_fill_finite_lift_endpoint
    {Y : Type*} [TopologicalSpace Y]
    (f : ℝ → Y) {a b : ℝ} (hab : a < b) (q : Y)
    (hC : ContinuousOn f (Ico a b)) (hL : Tendsto f (𝓝[Ico a b] b) (𝓝 q)) :
    ∃ F : ℝ → Y, ContinuousOn F (Icc a b) ∧
      EqOn F f (Ico a b) ∧ F b = q := by
  classical
  let F := fun t => if t=b then q else f t
  have hAt : F b = q := ite_eq_left rfl
  have hEq : EqOn F f (Ico a b) := fun t ht => ite_eq_right ht.2.ne
  refine ⟨F,?_,hEq,hAt⟩
  intro t ht
  by_cases he : t = b
  · subst t
    have hset : Icc a b = Ico a b ∪ {b} := by
      ext s
      constructor
      · intro hs
        rcases lt_or_eq_of_le hs.2 with hlt | heq
        · exact Or.inl ⟨hs.1,hlt⟩
        · exact Or.inr (mem_singleton_iff.mpr heq)
      · rintro (hs|hs)
        · exact ⟨hs.1,hs.2.le⟩
        · have heq : s = b := hs
          subst s
          exact ⟨hab.le,le_rfl⟩
    change Tendsto F (𝓝[Icc a b] b) (𝓝 (F b))
    rw [hset,nhdsWithin_union,hAt]
    apply tendsto_sup.mpr
    refine ⟨hL.congr' (mem_of_superset (self_mem_nhdsWithin : Ico a b ∈ 𝓝[Ico a b] b) (fun t ht => (hEq ht).symm)),?_⟩
    rw [nhdsWithin_singleton]
    change map F (pure b) ≤ 𝓝 q
    rw [Filter.map_pure,hAt]
    exact pure_le_nhds _
  · have ht' : t ∈ Ico a b := ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
    have hMem : Ico a b ∈ 𝓝[Icc a b] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht'.2)]
        with y hy hy'
      exact ⟨hy.1,hy'⟩
    have hSub : 𝓝[Icc a b] t ≤ 𝓝[Ico a b] t := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr hMem)
    change Tendsto F (𝓝[Icc a b] t) (𝓝 (F t))
    rw [hEq ht']
    exact (hC t ht').mono_left hSub |>.congr' (mem_of_superset hMem (fun s hs => (hEq hs).symm))

end
end EMClassification
#print axioms EMClassification.horizon_generator_fill_finite_lift_endpoint