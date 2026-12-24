import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOCK_COLUMN_OF_ANY_TRUE_ANGULAR_AND_TIME_PRODUCT_IN_A_SMOOTH_SPACETIME_FAMILY_EQUALS_THE_VELOCITY_OF_THE_VERY_SAME_FIXED_ANGLE_CURVE_WITH_NO_UNIT_RESCALING_R3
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

theorem the_native_first_clock_column_of_an_original_time_and_angle_parametrized_null_sheet_is_its_genuine_fixed_angle_spacetime_velocity
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (Q:ℝ×V→M) (t:ℝ) (y:V) (reg:MDifferentiableAt 𝓘(ℝ,ℝ×V) STModel Q (t,y)):
    velocity (fun s:ℝ=>Q (s,y)) t=mfderiv 𝓘(ℝ,ℝ×V) STModel Q (t,y) (1,0):=by
  let I:=𝓘(ℝ,ℝ×V)
  let l:=fun s:ℝ=>(s,y)
  have j:HasDerivAt l (1,0) t:=(hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have ml:MDifferentiableAt RModel I l t:=mdifferentiableAt_iff_differentiableAt.mpr j.differentiableAt
  have written:fderiv ℝ l t (1:ℝ)=((1:ℝ),(0:V)):=by
    rw [j.hasFDerivAt.fderiv]
    change (1:ℝ) • ((1:ℝ),(0:V))=((1:ℝ),(0:V))
    rw [one_smul]
  have wr:mfderiv RModel I l t (1:ℝ)=((1:ℝ),(0:V)):=by
    rw [mfderiv_eq_fderiv];exact written
  change mfderiv RModel STModel (Q ∘ l) t (1:ℝ)=_
  rw [mfderiv_comp t reg ml]
  change (mfderiv I STModel Q (t,y)) (mfderiv RModel I l t (1:ℝ))=(mfderiv I STModel Q (t,y)) ((1:ℝ),(0:V))
  exact congrArg (fun v:ℝ×V=>mfderiv I STModel Q (t,y) v) wr
end
end EMClassification
#print axioms EMClassification.the_native_first_clock_column_of_an_original_time_and_angle_parametrized_null_sheet_is_its_genuine_fixed_angle_spacetime_velocity
