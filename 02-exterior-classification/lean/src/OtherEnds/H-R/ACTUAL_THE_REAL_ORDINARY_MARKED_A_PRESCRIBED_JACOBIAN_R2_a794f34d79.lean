import TOD6_OTHER_END_ACTUAL_AT_THE_TRUE_AXIS_OF_THE_ORIGINAL_DOUBLE_EXPONENTIAL_THE_EXACT_FRECHET_DERIVATIVE_IS_THE_INVERTIBLE_FOUR_PHYSICAL_COLUMNS_IN_ORDER
import TOD6_OTHER_END_ACTUAL_THE_TRUE_DOUBLE_EXPONENTIAL_OF_THE_ACTUAL_MARKED_ORDINARY_GENERATOR_HAS_ITS_OWN_PHYSICAL_LOCAL_INVERSE_AT_THE_AXIS_WITH_THE_CANONICAL_UNIQUE_ZERO_HEIGHT_TRANSVERSE_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1800000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original returned inverse still lands in spacetime; no separate
inverse, Jacobian, tame constant or choice of transverse is assumed. -/
theorem ClassificationInput.other_end_actual_canonical_marked_tube_has_a_true_invertible_axis_derivative_with_the_four_genuine_columns
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (s:ℝ) (hW:∀ y∈(extChartAt STModel (γ s)).target,ContDiffAt ℝ ∞ (writtenTime W (γ s)) y)
    (hS:LightScreen (H.g (γ s)) (L (γ s)) (E 0 s) (E 1 s)) (hk:H.g (γ s) (L (γ s)) (L (γ s))=0)
    (hPair:H.g (γ s) (L (γ s)) (W (γ s))≠0) (hF:H.g (γ s) (L (γ s)) (H.timeDirection (γ s))<0)
    (hJ:let p:=γ s
      ∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let x:OriginalGeneratorTubeParameters:=(s,(0,0))
    let N:=fun t:ℝ => fun b:ℝ×ℝ => H.originalMarkedOrbitTransverse γ L W E (b,t)
    let p:=γ s
    ∃ J:OriginalGeneratorTubeParameters≃L[ℝ]SpaceTimeModel,
      HasFDerivAt ((extChartAt STModel p) ∘ H.horizonOriginalActualPhysicalTube γ (E 0) (E 1) N) J.toContinuousLinearMap x ∧
      ∀ v:OriginalGeneratorTubeParameters,J v=v.1 • chartForward p p (L p)+v.2.1.1 • chartForward p p (E 0 s)+
        v.2.1.2 • chartForward p p (E 1 s)+v.2.2 • chartForward p p (N s 0) := by
  let p:=γ s
  let x:OriginalGeneratorTubeParameters:=(s,(0,0))
  let N:=fun t:ℝ => fun b:ℝ×ℝ => H.originalMarkedOrbitTransverse γ L W E (b,t)
  let G:=H.g p
  let lam:=fun q:M => -(H.g q (W q))
  have hGram:horizonScreenGramDet G (E 0 s) (E 1 s)≠0:=by
    change H.g p (E 0 s) (E 0 s)*H.g p (E 1 s) (E 1 s)-H.g p (E 0 s) (E 1 s)^2≠0
    have hh:=congrArg₂ (·-·) (congrArg₂ (·*·) hS.XX hS.YY) (congrArg (fun t:ℝ => t^2) hS.XY)
    exact hh.trans_ne (by norm_num)
  have hs: p∈(extChartAt STModel p).source:=mem_extChartAt_source _
  have hSlots:=H.original_horizon_physical_transverse_slots p (L p) (E 0 s) (E 1 s) (W p) hk hS.kX hS.kY hPair hGram hF
  have hN₀:N s 0=H.originalHorizonPhysicalTransverse p (L p) (E 0 s) (E 1 s) (W p):=
    H.other_end_actual_zero_launch_transverse_of_the_true_marked_orbit_is_the_canonical_physical_observer_independent_vector γ L W E s
  have hNZ:=H.other_end_actual_native_double_exponential_over_its_true_marked_orbit_is_smooth_in_generator_time_both_disk_variables_and_height γ hγ L W E p s hs hW hPair hGram hJ
  let Z:=writtenOriginalMarkedFrame γ L E p
  have hZ:ContDiffAt ℝ ∞ Z s:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart γ hγ L E lam p s hs hJ
  let U:=fun q:OriginalGeneratorTubeParameters => (q.2.1,q.1)
  have hU:ContDiffAt ℝ (1+1) U x:=contDiffAt_snd.fst.prodMk contDiffAt_fst
  have hNC:ContDiffAt ℝ (1+1) (fun q:OriginalGeneratorTubeParameters =>
      chartForward p (H.horizonOriginalCentralPhysicalDisk γ (E 0) (E 1) q.1 q.2.1) (N q.1 q.2.1)) x :=
    (hNZ.2.2.2.of_le (by simp)).comp (f:=U) x hU
  have h₁:H.g p (L p) (N s 0)=1:=by rw [hN₀];exact hSlots.1
  have h₂:H.g p (E 0 s) (N s 0)=0:=by rw [hN₀];exact hSlots.2.1
  have h₃:H.g p (E 1 s) (N s 0)=0:=by rw [hN₀];exact hSlots.2.2.1
  apply H.other_end_actual_real_double_exponential_axis_jacobian_is_equal_to_the_four_original_spacetime_frame_columns γ (E 0) (E 1) N s (L p) hγ.continuousAt hS hk h₁ h₂ h₃
  · exact (hZ.fst.fst.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact (hZ.snd.fst.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact (hZ.snd.snd.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact hNC
  · let F:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
    let f:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
    let g:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
    have hD:HasDerivAt Z (F (Z s)) s:=(hJ s hs).1
    have hV:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (γ t)) (chartForward p p (L p)) s :=
      (g.comp f).hasFDerivAt.comp_hasDerivAt s hD
    exact hV.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℝ ((ℝ×ℝ)×ℝ)).hasFDerivAt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_canonical_marked_tube_has_a_true_invertible_axis_derivative_with_the_four_genuine_columns
