import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COMPLETE_STATIONARY_FLOW_READ_IN_ANY_ONE_ACTUAL_CHART_HAS_ITS_TRUE_PHYSICAL_KILLING_VELOCITY_AT_EVERY_NATIVE_TIME_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem the_time_column_of_a_genuine_joint_spacetime_immersion_is_the_same_physical_velocity_of_its_actual_fixed_label_curve
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C:E×ℝ→M) (b:E) (t:ℝ)
    (jc:MDifferentiableAt 𝓘(ℝ,E×ℝ) STModel C (b,t)):
    velocity (fun s:ℝ=>C (b,s)) t=mfderiv 𝓘(ℝ,E×ℝ) STModel C (b,t) (0,1):=by
  let l:=fun s:ℝ=>(b,s)
  have j:HasDerivAt l ((0,1):E×ℝ) t:=(hasDerivAt_const t b).prodMk (hasDerivAt_id t)
  have value:fderiv ℝ l t 1=(0,1):=j.differentiableAt.hasFDerivAt.hasDerivAt.unique j
  have h:MDifferentiableAt RModel 𝓘(ℝ,E×ℝ) l t:=mdifferentiableAt_iff_differentiableAt.mpr j.differentiableAt
  have Cj:MDifferentiableAt 𝓘(ℝ,E×ℝ) STModel C (l t):=jc
  have both:=mfderiv_comp_apply t Cj h (1:ℝ)
  have me:(mfderiv RModel 𝓘(ℝ,E×ℝ) l t : ℝ→L[ℝ](E×ℝ))=fderiv ℝ l t:=mfderiv_eq_fderiv
  have val:(mfderiv RModel 𝓘(ℝ,E×ℝ) l t : ℝ→L[ℝ](E×ℝ)) (1:ℝ)=((0,1):E×ℝ):=(DFunLike.congr_fun me (1:ℝ)).trans value
  exact both.trans (congrArg (fun v:E×ℝ=>mfderiv 𝓘(ℝ,E×ℝ) STModel C (l t) v) val)
end
end EMClassification
#print axioms EMClassification.the_time_column_of_a_genuine_joint_spacetime_immersion_is_the_same_physical_velocity_of_its_actual_fixed_label_curve
