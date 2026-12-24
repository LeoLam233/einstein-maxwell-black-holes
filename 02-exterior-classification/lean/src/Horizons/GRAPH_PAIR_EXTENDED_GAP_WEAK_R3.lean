import TOD6_HORIZON_PHYSICAL_GRAPH_GAP_WEAK_ON_COMPACT
import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_actual_nullAxis_eq_writtenBasis (i : Fin 3) :
    nullAreaWrittenAxis i = horizonWrittenBasis i := by
  rw [horizonWrittenBasis,EuclideanSpace.basisFun_apply]
  rfl

/-- The lower negative and upper zero physical conormal signs give
the true divergence form for the same locally extended gap. -/
theorem horizon_graph_pair_to_extended_gap_weak
    (G : Cov2) (b w v : SpaceModel → ℝ) {r T B : ℝ}
    (_hr : 0 < r) (hB : 0 ≤ B)
    (hEq : EqOn v (w-b) (closedBall 0 r))
    (hED : ∀ x ∈ closedBall (0:SpaceModel) r, fderiv ℝ v x = fderiv ℝ (w-b) x)
    (hBox : ∀ x ∈ closedBall (0:SpaceModel) r, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hJets : ∀ x ∈ closedBall (0:SpaceModel) r, ∀ t ∈ Icc (-T) T,
      (∀ i j, ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) t) ∧
      ∀ i, ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) t)
    (hAb : ∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (b x) j) (closedBall 0 r))
    (hCb : ∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (b x)) (closedBall 0 r))
    (hAw : ∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (w x) j) (closedBall 0 r))
    (hCw : ∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (w x)) (closedBall 0 r)) :
    let K := closedBall (0:SpaceModel) r
    let μ := (volume : Measure SpaceModel).restrict K
    let A := horizonPhysicalGraphA G
    let C := horizonPhysicalGraphC G
    let D := fun (f : SpaceModel → ℝ) x i => fderiv ℝ f x (horizonWrittenBasis i)
    let drift := fun x i => ∫ θ in (0:ℝ)..1,
      (∑ j : Fin 3, deriv (fun u => A x i u j) (b x+θ*(w x-b x))*D w x j)+
      deriv (C x i) (b x+θ*(w x-b x))
    (∀ᵐ x ∂μ, DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ w x) →
    (∀ i, ∀ᵐ x ∂μ, |D b x i| ≤ B) → (∀ i, ∀ᵐ x ∂μ, |D w x i| ≤ B) →
    (∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → (∀ x, 0 ≤ ψ x) → tsupport ψ ⊆ closedBall 0 r →
      let F := fun (f : SpaceModel → ℝ) x =>
        ∑ i : Fin 3, ((∑ j : Fin 3, A x i (f x) j*D f x j)+C x i (f x))*D ψ x i
      (∫ x, F b x) ≤ 0 ∧ (∫ x, F w x) = 0) →
    ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → (∀ x, 0 ≤ ψ x) → tsupport ψ ⊆ K →
      0 ≤ ∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, A x i (b x) j*D v x j)+drift x i*v x)*D ψ x i ∂μ := by
  dsimp only
  intro hDiff hDb hDw hSigns ψ hψ hP hS
  obtain ⟨hSub,hSol⟩ := hSigns ψ hψ hP hS
  have h := horizon_physical_graph_gap_weak_on_compact G b w
    (isCompact_closedBall (0:SpaceModel) r) ψ (hψ.of_le (by norm_num)) hS
    hBox hJets hAb hCb hAw hCw hB hDiff
    (by simpa only [horizon_actual_nullAxis_eq_writtenBasis] using hDb)
    (by simpa only [horizon_actual_nullAxis_eq_writtenBasis] using hDw)
    (by simpa only [horizon_actual_nullAxis_eq_writtenBasis] using hSub)
    (by simpa only [horizon_actual_nullAxis_eq_writtenBasis] using hSol)
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure SpaceModel)) measurableSet_closedBall] with x hx
  simp only [horizon_actual_nullAxis_eq_writtenBasis,hED x hx,hEq hx,Pi.sub_apply]

end
end EMClassification
#print axioms EMClassification.horizon_actual_nullAxis_eq_writtenBasis
#print axioms EMClassification.horizon_graph_pair_to_extended_gap_weak
