import TOD6_OTHER_END_ACTUAL_THE_ANGULAR_COORDINATE_AND_GENERATOR_TIME_PRODUCT_RETAINS_THE_EXACT_PHYSICAL_NULL_CLOCK_COLUMN_AS_THE_NATIVE_VELOCITY_OF_ITS_ACTUAL_FIXED_LABEL_CURVE_R4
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

theorem the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (Q:V×ℝ→M) (y:V) (t:ℝ) (reg:MDifferentiableAt 𝓘(ℝ,V×ℝ) STModel Q (y,t)):
    velocity (fun s:ℝ=>Q (y,s)) t=mfderiv 𝓘(ℝ,V×ℝ) STModel Q (y,t) (0,1):=by
  let I:=𝓘(ℝ,V×ℝ)
  let l:=fun s:ℝ=>(y,s)
  have j:HasDerivAt l (0,1) t:=(hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have ml:MDifferentiableAt RModel I l t:=mdifferentiableAt_iff_differentiableAt.mpr j.differentiableAt
  have written:fderiv ℝ l t (1:ℝ)=((0:V),(1:ℝ)):=by
    rw [j.hasFDerivAt.fderiv]
    change (1:ℝ) • ((0:V),(1:ℝ))=((0:V),(1:ℝ))
    rw [one_smul]
  have wr:mfderiv RModel I l t (1:ℝ)=((0:V),(1:ℝ)):=by
    rw [mfderiv_eq_fderiv];exact written
  change mfderiv RModel STModel (Q ∘ l) t (1:ℝ)=_
  rw [mfderiv_comp t reg ml]
  change (mfderiv I STModel Q (y,t)) (mfderiv RModel I l t (1:ℝ)) = (mfderiv I STModel Q (y,t)) ((0:V),(1:ℝ))
  exact congrArg (fun v:V×ℝ=>mfderiv I STModel Q (y,t) v) wr
end
end EMClassification
#print axioms EMClassification.the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity
