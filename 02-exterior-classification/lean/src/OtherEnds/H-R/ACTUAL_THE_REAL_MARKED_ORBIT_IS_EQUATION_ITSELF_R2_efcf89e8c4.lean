import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- Scalar time, a smooth autonomous vector field at the true marked state,
and the germ of the actual ODE imply full smoothness in physical time.
This is independent of any transverse smoothness of the family of orbits. -/
theorem other_end_actual_an_autonomous_marked_trajectory_is_smooth_from_its_actual_local_differential_equation
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z:ℝ→E) (G:E→E) (s:ℝ)
    (hG:ContDiffAt ℝ ∞ G (Z s)) (hD:∀ᶠ t:ℝ in 𝓝 s,HasDerivAt Z (G (Z t)) t) : ContDiffAt ℝ ∞ Z s := by
  obtain ⟨U,hU,hO,hs⟩:=mem_nhds_iff.mp hD
  have hCU:ContinuousOn Z U:=fun t ht => (hU ht).continuousAt.continuousWithinAt
  let A:E→L[ℝ](ℝ→L[ℝ]E):=(ContinuousLinearMap.smulRightL ℝ ℝ E) (ContinuousLinearMap.id ℝ ℝ)
  have hDF (t:ℝ) (ht:t∈U):HasFDerivAt Z (A (G (Z t))) t:=by
    have he:A (G (Z t))=ContinuousLinearMap.toSpanSingleton ℝ (G (Z t)):=by rfl
    rw [he]
    exact (hU ht).hasFDerivAt
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero => exact (contDiffOn_zero.mpr hCU).contDiffAt (hO.mem_nhds hs)
  | succ k ih =>
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t:ℝ => A (G (Z t)),⟨U,hO.mem_nhds hs,hDF⟩,?_⟩
    have hC:ContDiffAt ℝ k (G ∘ Z) s:=(hG.of_le (by simp)).comp (f:=Z) s ih
    exact A.contDiff.contDiffAt.comp (f:=G ∘ Z) s hC

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (p:M) (s:ℝ) (hs:γ s∈(extChartAt STModel p).source)
    (hD:∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ContDiffAt ℝ ∞ (writtenOriginalMarkedFrame γ L E p) s := by
  apply other_end_actual_an_autonomous_marked_trajectory_is_smooth_from_its_actual_local_differential_equation
    _ (originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)) s (hD s hs).2
  filter_upwards [hγ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)] with t ht
  exact (hD t ht).1

end
end EMClassification
#print axioms EMClassification.other_end_actual_an_autonomous_marked_trajectory_is_smooth_from_its_actual_local_differential_equation
#print axioms EMClassification.ClassificationInput.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
