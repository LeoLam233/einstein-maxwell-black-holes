import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.originalPhysicalLongitudinalSlot (H:ClassificationInput (M:=M) (S:=S))
    (F:OriginalGeneratorTubeParameters→M) (q:OriginalGeneratorTubeParameters):ℝ:=
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  H.g (F q) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F q d) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F q d)

theorem ClassificationInput.other_end_actual_at_every_true_physical_tube_source_the_intrinsic_longitudinal_scalar_has_height_derivative_exactly_the_written_immersion_metric_jet
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (F:OriginalGeneratorTubeParameters→M) (a:ℝ×ℝ) (s r:ℝ):
    let e:=extChartAt STModel p
    let x:OriginalGeneratorTubeParameters:=(r,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    let d:OriginalGeneratorTubeParameters:=(0,(0,1))
    (∀ᶠ y in 𝓝 x,F y∈e.source) → ContDiffAt ℝ (1+1) (e ∘ F) x →
      HasDerivAt (fun t:ℝ => H.originalPhysicalLongitudinalSlot F (t,(a,s)))
        (immersionDM (coordTensor H.g p) (e ∘ F) x n d d) r := by
  dsimp only
  intro hSource hC
  let e:=extChartAt STModel p
  let B:=e ∘ F
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let line:=fun t:ℝ => ((t,(a,s)):OriginalGeneratorTubeParameters)
  let x:=line r
  let J:=fun q:OriginalGeneratorTubeParameters => fderiv ℝ B q d
  let Ω:=F ⁻¹' e.source
  have hS:x∈interior Ω:=mem_interior_iff_mem_nhds.mpr hSource
  have hp:F x∈e.source:=(show x∈Ω from interior_subset hS)
  have hM₀:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (B x):=
    (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))
  have hM:ContDiffAt ℝ 1 (fun q => chartB (coordTensor H.g p) (B q)) x:=
    (hM₀.of_le (by simp)).comp (f:=B) x (hC.of_le (by norm_num))
  have hJ:ContDiffAt ℝ 1 J x:=(hC.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  let G:=fun q:OriginalGeneratorTubeParameters => immersionMetric (coordTensor H.g p) B q d d
  have hG:ContDiffAt ℝ 1 G x:=(hM.clm_apply hJ).clm_apply hJ
  have hFd:HasFDerivAt G (fderiv ℝ G x) x:=(hG.differentiableAt (by norm_num)).hasFDerivAt
  have hL:HasDerivAt line n r:=(hasDerivAt_id' r).prodMk (hasDerivAt_const r (a,s))
  have dh:HasDerivAt (fun t:ℝ => G (line t)) (immersionDM (coordTensor H.g p) B x n d d) r:=
    hFd.comp_hasDerivAt_of_eq r hL rfl
  apply dh.congr_of_eventuallyEq
  have hL':Tendsto line (𝓝 r) (𝓝 x):=hL.continuousAt.tendsto
  have hBB:ContDiffAt ℝ (1+1) B x:=hC
  filter_upwards [hL'.eventually (isOpen_interior.mem_nhds hS),hL'.eventually (hBB.eventually (by norm_num))] with t ht hT
  exact (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    p F (line t) d d (mem_interior_iff_mem_nhds.mp ht) (hT.differentiableAt (by norm_num))).2.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_at_every_true_physical_tube_source_the_intrinsic_longitudinal_scalar_has_height_derivative_exactly_the_written_immersion_metric_jet
