import TOD6_HORIZON_FINITE_FAMILY_COMPACT_BOUND
import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_pair_slope_on_small_physical_ball
    (b w : SpaceModel → ℝ) {L : NNReal} (hb : LipschitzWith L b)
    (hw : ContDiffAt ℝ (1+1) w 0) :
    ∃ r > 0, ∃ B ≥ 0, let K := closedBall (0:SpaceModel) r
      let μ := (volume : Measure SpaceModel).restrict K
      ContinuousOn w K ∧
      (∀ i : Fin 3, ContinuousOn (fun x => fderiv ℝ w x (horizonWrittenBasis i)) K) ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ w x) ∧
      (∀ i : Fin 3, ∀ᵐ x ∂μ, |fderiv ℝ b x (horizonWrittenBasis i)| ≤ B) ∧
      (∀ x ∈ K, ∀ i : Fin 3, |fderiv ℝ w x (horizonWrittenBasis i)| ≤ B) := by
  have hN := hw.eventually (by norm_num)
  obtain ⟨U,hU,hOpen,h₀⟩ := _root_.mem_nhds_iff.mp hN
  obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hOpen.mem_nhds h₀)
  let K := closedBall (0:SpaceModel) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hCAt (x : SpaceModel) (hx : x ∈ U) : ContDiffAt ℝ (1+1) w x := hU hx
  have hWD : ContDiffOn ℝ (1+1) w U := fun x hx => (hCAt x hx).contDiffWithinAt
  have hw₀ : ContinuousOn w K := hWD.continuousOn.mono hR
  have hwD (i : Fin 3) : ContinuousOn
      (fun x => fderiv ℝ w x (horizonWrittenBasis i)) K :=
    ((hWD.continuousOn_fderiv_of_isOpen hOpen (by norm_num)).clm_apply continuousOn_const).mono hR
  obtain ⟨N,hN₀,hN⟩ := horizon_finite_family_uniform_bound_on_compact _ hK hwD
  let B := max N (L:ℝ)
  refine ⟨r,hr,B,hN₀.trans (le_max_left _ _),hw₀,hwD,?_,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae (hb.ae_differentiableAt (μ:=(volume : Measure SpaceModel))),
      ae_restrict_mem (μ:=(volume : Measure SpaceModel)) hK.measurableSet] with x hx hX
    exact ⟨hx,(hCAt x (hR hX)).differentiableAt (by norm_num)⟩
  · intro i
    apply Eventually.of_forall
    intro x
    rw [← Real.norm_eq_abs]
    have hBi : ‖horizonWrittenBasis i‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
    exact ((fderiv ℝ b x).le_opNorm (horizonWrittenBasis i)).trans (by
      rw [hBi,mul_one]
      exact (norm_fderiv_le_of_lipschitz ℝ hb).trans (le_max_right _ _))
  · intro x hx i
    exact (hN i x hx).trans (le_max_left _ _)

end
end EMClassification
#print axioms EMClassification.horizon_pair_slope_on_small_physical_ball
