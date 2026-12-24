import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_MARKED_ODE_SOLUTIONS_MEETING_AT_DIFFERENT_TRUE_TIMES_HAVE_THE_SAME_SHIFTED_GERM_BY_LOCAL_UNIQUENESS_AT_THE_ACTUAL_STATE_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_TRUE_WRITTEN_JACOBIAN_IS_THE_ACTUAL_FULL_FRECHET_DERIVATIVE_AT_ANY_IN_CHART_LAUNCH_OF_A_REAL_MARKED_GENERATOR_NOT_ONLY_AT_THE_AXIS_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One time germ works for every launch, not one germ per launch.
Only the smooth original autonomous equation along the two orbits is used. -/
theorem ClassificationInput.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (L W:(a:M)→TVec a)
    (γ₁ γ₂:ℝ→M) (h₁:Continuous γ₁) (h₂:Continuous γ₂)
    (E₁ E₂:Fin 2→ℝ→SpaceTimeModel) (s t:ℝ) (hb:γ₁ s=γ₂ t)
    (he:∀ i:Fin 2,E₁ i s=E₂ i t) (hs:γ₁ s∈(extChartAt STModel p).source)
    (hDyn₁:∀ u:ℝ,γ₁ u∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ₁ L E₁ p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z u)) u ∧ ContDiffAt ℝ ∞ G (Z u))
    (hDyn₂:∀ u:ℝ,γ₂ u∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ₂ L E₂ p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z u)) u) :
    ∀ᶠ u in 𝓝 (0:ℝ),∀ (r:ℝ) (b:ℝ×ℝ),
      H.originalMarkedOrbitTube γ₁ L W E₁ (r,(b,s+u))=H.originalMarkedOrbitTube γ₂ L W E₂ (r,(b,t+u)) := by
  let e:=extChartAt STModel p
  let Z₁:=writtenOriginalMarkedFrame γ₁ L E₁ p
  let Z₂:=writtenOriginalMarkedFrame γ₂ L E₂ p
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
  have ht:γ₂ t∈e.source:=hb ▸ hs
  have hZ:Z₁ s=Z₂ t:=by
    change ((e (γ₁ s),chartForward p (γ₁ s) (L (γ₁ s))),(chartForward p (γ₁ s) (E₁ 0 s),chartForward p (γ₁ s) (E₁ 1 s)))=_
    exact Prod.ext (Prod.ext (congrArg e hb) (congrArg (fun q:M => chartForward p q (L q)) hb))
      (Prod.ext (congrArg₂ (fun (q:M) (v:SpaceTimeModel) => chartForward p q v) hb (he 0))
        (congrArg₂ (fun (q:M) (v:SpaceTimeModel) => chartForward p q v) hb (he 1)))
  have hNear₁:∀ᶠ u in 𝓝 s,γ₁ u∈e.source:=
    h₁.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)
  have hNear₂:∀ᶠ u in 𝓝 t,γ₂ u∈e.source:=
    h₂.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ht)
  have hD₁:∀ᶠ u in 𝓝 s,HasDerivAt Z₁ (G (Z₁ u)) u:=by
    filter_upwards [hNear₁] with u hu
    exact (hDyn₁ u hu).1
  have hD₂:∀ᶠ u in 𝓝 t,HasDerivAt Z₂ (G (Z₂ u)) u:=by
    filter_upwards [hNear₂] with u hu
    exact hDyn₂ u hu
  have hG:=horizon_actual_rebased_germs_of_two_smooth_autonomous_solution_orbits_agree_at_the_same_marked_state
    G Z₁ Z₂ s t hZ ((hDyn₁ s hs).2.of_le (by simp)) hD₁ hD₂
  have shift (v:ℝ):Tendsto (fun u:ℝ => v+u) (𝓝 0) (𝓝 v):=by
    have hh:Tendsto (fun u:ℝ => v+u) (𝓝 0) (𝓝 (v+0)):= (show ContinuousAt (fun u:ℝ => v+u) 0 from continuousAt_const.add continuousAt_id).tendsto
    simpa only [add_zero] using hh
  filter_upwards [hG,(shift s).eventually hNear₁,(shift t).eventually hNear₂] with u hZu hs' ht'
  intro r b
  have hA:=H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p γ₁ L W E₁ (s+u) hs' b r
  have hB:=H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p γ₂ L W E₂ (t+u) ht' b r
  exact hA.symm.trans ((congrArg (fun z:OriginalMarkedFrameState =>
    H.originalChartDoubleExponentialFromMarkedState p W (r,(b,z))) hZu).trans hB)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
