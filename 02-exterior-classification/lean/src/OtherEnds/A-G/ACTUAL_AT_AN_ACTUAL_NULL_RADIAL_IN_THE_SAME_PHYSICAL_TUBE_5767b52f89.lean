import TOD6_OTHER_END_ACTUAL_ALL_INTRINSIC_COMPONENTS_OF_THE_GENUINE_TUBE_METRIC_AT_ANY_REAL_ORIGINAL_TIME_ARE_SIMULTANEOUSLY_THE_SAME_RESTARTED_ZERO_TIME_COMPONENTS_ON_ONE_COMMON_THREE_PARAMETER_WIDTH
import TOD6_HORIZON_GENERATOR_TUBE_NULL_CROSS_EXACT_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



theorem ClassificationInput.other_end_actual_physical_null_radial_germ_and_its_affine_flight_pay_zero_true_intrinsic_height_derivative_for_every_cross_slot
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (F:OriginalGeneratorTubeParameters→M) (a:ℝ×ℝ) (s r:ℝ)
    (v:OriginalGeneratorTubeParameters) :
    let e:=extChartAt STModel p
    let B:=e ∘ F
    let x:OriginalGeneratorTubeParameters:=(r,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (∀ᶠ y in 𝓝 x,F y∈e.source) → ContDiffAt ℝ (1+1) B x →
      immersionA (coordTensor H.g p) B x n=0 →
      (fun y => H.originalIntrinsicTwoSlot F y n n)=ᶠ[𝓝 x] 0 →
      HasDerivAt (fun t:ℝ => H.originalIntrinsicTwoSlot F (t,(a,s)) v n) 0 r := by
  dsimp only
  intro hS hB hA hNull
  let e:=extChartAt STModel p
  let B:=e ∘ F
  let x:OriginalGeneratorTubeParameters:=(r,(a,s))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let G:=coordTensor H.g p
  let line:=fun t:ℝ => ((t,(a,s)):OriginalGeneratorTubeParameters)
  let Ω:=F ⁻¹' e.source
  have hI:x∈interior Ω:=mem_interior_iff_mem_nhds.mpr hS
  have hBB:ContDiffAt ℝ (1+1) B x:=hB
  have hEq(u w:OriginalGeneratorTubeParameters):
      (fun y => immersionMetric G B y u w)=ᶠ[𝓝 x] (fun y => H.originalIntrinsicTwoSlot F y u w):=by
    filter_upwards [isOpen_interior.mem_nhds hI,hBB.eventually (by norm_num)] with y hy hd
    exact (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p F y u w
      (mem_interior_iff_mem_nhds.mp hy) (hd.differentiableAt (by norm_num))).2
  have hg:RegularWrittenMetric G e.target:=actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _)
  obtain ⟨hJ,hD,hSym⟩:=hg (B x) (e.map_source hS.self_of_nhds)
  have hW:=horizon_generator_tube_null_cross_height_derivative G B x v n hJ hD hSym hB hA ((hEq n n).trans hNull)
  have hL:HasDerivAt line n r:=(hasDerivAt_id' r).prodMk (hasDerivAt_const r (a,s))
  have hJet:HasDerivAt (fun t:ℝ => immersionMetric G B (line t) v n) (immersionDM G B x n v n) r:=
    (immersionMetric_diff (j:=B) hJ hBB v n).hasFDerivAt.comp_hasDerivAt_of_eq r hL rfl
  rw [hW] at hJet
  exact hJet.congr_of_eventuallyEq (hL.continuousAt.tendsto.eventually (hEq v n).symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_physical_null_radial_germ_and_its_affine_flight_pay_zero_true_intrinsic_height_derivative_for_every_cross_slot
