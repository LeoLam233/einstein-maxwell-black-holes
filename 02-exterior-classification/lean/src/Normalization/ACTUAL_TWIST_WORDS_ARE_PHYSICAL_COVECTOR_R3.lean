import TOD2_NORM_ACTUAL_TWIST_HODGE_ORIGINAL_WORD_SUPPLY_R4
import TOD2_NORM_ACTUAL_PHASE_TWIST_DOUBLE_SCALE_R3
import TOD2_NORM_ACTUAL_PHASE_MATRIX_READ_R5

/-! The raw native words that already satisfy the one
uniform rate are exactly the original normalized Killing
twist covector. This is where the rate and the physical
Maxwell source merge, before selecting a height. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4400000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_actual_stationary_time_one_from_raw_regular
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (z:V4)
    (fr:DifferentiableAt ℝ f (normNativeOriginalSpatialProjection z))
    (br:∀i,DifferentiableAt ℝ (fun y=>b y i) (normNativeOriginalSpatialProjection z)) :
    let P := normNativeOriginalSpatialProjection
    let g : Cov2 := fun w=>normOriginalStationaryMetricBlock (f (P w)) (b (P w)) (h (P w))
    DifferentiableAt ℝ (normNativeSourceTimeOne g) z := by
  intro P g
  let R : V4→Ix4→ℝ := fun w=>Fin.cases (-(f (P w))) (b (P w))
  let B : SectionCovector V4 := fun w=>∑i:Ix4,R w i • axisRead i
  have eq : normNativeSourceTimeOne g=B := by
    funext w
    refine norm_chart_covector_eq_from_axes (normNativeSourceTimeOne g) B w (fun i=>?_)
    unfold normNativeSourceTimeOne
    rw [chartB_axes]
    show R w i=(∑j:Ix4,R w j • axisRead j) (eAxis i)
    have axis (j:Ix4) : axisRead j (eAxis i)=if j=i then 1 else 0 := rfl
    simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    simp [axis,mul_ite]
  rw [eq]
  have rd (i:Ix4) : DifferentiableAt ℝ (fun w=>R w i) z := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact (fr.comp z P.differentiableAt).neg
    · exact (br i).comp z P.differentiableAt
  exact DifferentiableAt.fun_sum (fun i _=>(rd i).smul (differentiableAt_const _))

theorem norm_actual_normalized_twist_covector_reads_same_raw_words
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (z:V4)
    (fr:DifferentiableAt ℝ f (normNativeOriginalSpatialProjection z))
    (br:∀i,DifferentiableAt ℝ (fun y=>b y i) (normNativeOriginalSpatialProjection z)) (i:Ix4) :
    let P := normNativeOriginalSpatialProjection
    let g : Cov2 := fun w=>normOriginalStationaryMetricBlock (f (P w)) (b (P w)) (h (P w))
    normNativeSourceTwist g 1 z (eAxis i)=normActualNativeTwistCutWords f b h (P z) i := by
  intro P g
  have reg := norm_actual_stationary_time_one_from_raw_regular f b h z fr br
  have same : normNativeSourceTimeTwo g z=normActualNormalizedKillingTwoOnCut f b (P z) := by
    ext a b₀
    rw [←norm_actual_native_KillingTwo_is_longitudinal_exterior g z reg]
    exact norm_actual_normalized_Killing_native_exact_block f b h z fr br a b₀
  unfold normNativeSourceTwist normActualNativeTwistCutWords
  rw [chartB_axes,writtenFixedHodge_eq_physical,same]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_time_one_from_raw_regular
#print axioms EMClassification.norm_actual_normalized_twist_covector_reads_same_raw_words
