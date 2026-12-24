import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_COALESCING_SIGNED_SHEETS_PRODUCE_THE_ORIGINAL_TRANSVERSE_TEST
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD6_OTHER_END_ACTUAL_TRUE_ANGLE_CURVE_PAYS_BOTH_PHYSICAL_ACCELERATION_ROWS
import TOD6_OTHER_END_ACTUAL_THREE_REAL_TRANSVERSE_READINGS_CLOSE_THE_JOINT_KERNEL_DIMENSION
import TOD6_OTHER_END_ACTUAL_ACCELERATION_VECTOR_BY_UNIT_TANGENT_AND_TRUE_JOINT_KERNEL
import TOD6_OTHER_END_ACTUAL_TRUE_UNIT_ARC_HAS_COVARIANTLY_ORTHOGONAL_ACCELERATION_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_REGULAR_REAL_CURVE_SPEED_IS_SMOOTH_AND_POSITIVE_R2
import TOD6_OTHER_END_ACTUAL_SMALL_ANGLE_PHYSICAL_ROOM_GIVES_SAME_NATIVE_RANK_TEST
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The actual curvature vector on the original retained corner curve is
exactly 2 K(t,t)(v+w)/|v+w|². All three components come from the signed
constraints, varying true metric and their actual one-dimensional kernel. -/
theorem OriginalKIDEndContext.other_end_actual_true_small_corner_unit_arc_has_exact_acceleration_vector
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ, ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s,
      R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∀ (c : ℝ → SpaceModel) (t : ℝ), c t=B.c.x → ContDiffAt ℝ 2 c t →
      (∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0) →
      (∀ᶠ z in 𝓝 t, Q.raw.otherEndActualCutBilinear Q.selectedEnd (c z) (deriv c z) (deriv c z)=1) →
      let x := B.c.x
      let u := deriv c t
      let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
      deriv (deriv c) t + normCutIntrinsicGamma Q.endMetric x u u =
        (2*endMatrixPair (Q.endSecond x) u u / h (B.c.v+B.c.w) (B.c.v+B.c.w)) • (B.c.v+B.c.w) := by
  obtain ⟨r,hr,hT⟩ := Q.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
  obtain ⟨b,_,hBr⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max (max r b) Q.R
  refine ⟨R,hr.trans ((le_max_left r b).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX hSm c t hx hc hZero hUnit
  let x := B.c.x
  let u := deriv c t
  let v := B.c.v
  let w := B.c.w
  let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
  let a := deriv (deriv c) t + normCutIntrinsicGamma Q.endMetric x u u
  have hRX : Q.R < ‖x‖ := (le_max_right _ _).trans_lt hX
  have hb : b < ‖x‖ := ((le_max_right r b).trans (le_max_left _ _)).trans_lt hX
  have hFar : ∀ᶠ y in 𝓝 x, b<‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hb
  have hMetric (y : SpaceModel) (hy : b<‖y‖) (a b' : SpaceModel) :=
    (hBr y hy).2.2.2 a b'
  have hSym (y : SpaceModel) (a b' : SpaceModel) :
      Q.raw.otherEndActualCutBilinear Q.selectedEnd y a b' =
        Q.raw.otherEndActualCutBilinear Q.selectedEnd y b' a := by
    rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric,
      Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric,
      actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hM : ∀ᶠ y in 𝓝 x, ∀ a b', endMatrixPair (Q.endMetric y) a b'=endMatrixPair (Q.endMetric y) b' a :=
    hFar.mono (fun y hy a b' => (hMetric y hy a b').trans ((hSym y a b').trans (hMetric y hy b' a).symm))
  have hj : Tendsto c (𝓝 t) (𝓝 x) := by
    change Tendsto c (𝓝 t) (𝓝 B.c.x)
    simpa only [hx] using hc.continuousAt.tendsto
  have hu : ∀ᶠ z in 𝓝 t, endMatrixPair (Q.endMetric (c z)) (deriv c z) (deriv c z)=1 := by
    filter_upwards [hj.eventually hFar,hUnit] with z hz hU
    exact (hMetric (c z) hz _ _).trans hU
  have hDiff (i j : Ix3) : DifferentiableAt ℝ (fun y => Q.endMetric y i j) x :=
    (Q.norm_actual_original_endMetric_contDiffAt_top (Q.selectedEnd.ι x) hRX (by simp) i j).differentiableAt (by simp)
  have haO := other_end_actual_true_unit_arc_is_covariantly_orthogonal_to_own_acceleration
    Q.endMetric c t (deriv (deriv c) t) (hc.differentiableAt (by decide)).hasDerivAt
    ((hc.derivWithin (m:=1) (by decide)).differentiableAt_one.hasDerivAt)
    (by simpa only [hx] using hDiff) (by simpa only [hx] using (hBr x hb).2.1) (by simpa only [hx] using hM) hu
  rw [hx] at haO
  have haPerp : h a u=0 := (hMetric x hb a u).symm.trans haO
  obtain ⟨hvu,hwu,hva,hwa⟩ := B.actual_signed_hessians_give_both_tangencies_and_the_same_genuine_acceleration c t hx hc hZero
  obtain ⟨p,q,hp,hq,hq'⟩ := hT x₀ s B (((le_max_left r b).trans (le_max_left _ _)).trans_lt hX) hSm
  obtain ⟨A,hDim,hA⟩ := other_end_actual_native_pair_of_transverse_rows_has_a_one_dimensional_common_kernel
    (fderiv ℝ B.f x) (fderiv ℝ B.g x) p q hp hq hq'
  have hRead (a b' : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b'
  have hv : h v v=1 := (hRead v v).trans B.c.data.1
  have hw : h w w=1 := (hRead w w).trans B.c.data.2.1
  obtain ⟨_,hSum,_⟩ := other_end_actual_corner_gap_square_logarithmic_rate h (hSym x) v w v hv hw
  have hS : h (v+w) (v+w)≠0 := by linarith only [hSum,hSm]
  have hu' : h u u=1 := by simpa only [hx] using hUnit.self_of_nhds
  apply other_end_actual_acceleration_exactly_from_native_kernel_and_unit_parameter
    h (hSym x) v w u a _ hv hw hS hu' hvu hwu haPerp hva hwa A hDim
  intro z hz₁ hz₂
  rw [hA,B.f_row,B.g_row,map_neg,LinearMap.neg_apply]
  change ((B.κ * -h v z),(B.μ * h w z)) = 0
  simp only [hz₁,hz₂,neg_zero,mul_zero,Prod.zero_eq_mk]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_small_corner_unit_arc_has_exact_acceleration_vector
