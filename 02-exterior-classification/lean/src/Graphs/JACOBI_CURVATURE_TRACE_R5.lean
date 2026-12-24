import TOD4_GRAPH_ACTUAL_JACOBI_HESSIAN_SPATIAL_R2
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS

/-! The curvature in the actual normal Jacobi equation is the
same ambient Ric(n,n), with the timelike and spatial signs of
the same adapted frame. No surrogate sectional-curvature bound. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 950000

theorem graphNormalCurvature_trace_actualRicci
    (G : Cov2) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (e : Ix4 → SpaceTimeModel)
    (ortho : ∀ i j, chartB G x (e i) (e j) = normDFrame i j) :
    (∑ i : Ix3, chartB G x
      (normChartCurvature G x (e 0) (e i.succ) (e 0)) (e i.succ)) =
      -normActualHamiltonianRicci G x e 0 0 := by
  rw [norm_actual_hamiltonian_ricci_diagonal M near e ortho 0,
    norm_actual_hamiltonian_curvature_0000,neg_zero,zero_add,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change normLowerCurvature G x (e 0) (e i.succ) (e 0) (e i.succ) =
    -normLowerCurvature G x (e i.succ) (e 0) (e 0) (e i.succ)
  exact norm_actual_curvature_antisymm_first G x _ _ _ _

theorem graphNormalCurvature_linear_first
    (G : Cov2) (x U V W : SpaceTimeModel) (L : ℝ) :
    normChartCurvature G x (L • U) V W = L • normChartCurvature G x U V W := by
  unfold normChartCurvature
  simp only [map_smul,smul_apply,smul_add,smul_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphFamilyNormalJacobi_trace_of_actual_frame
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ)
    (x w : E) (z C : Ix3 → E) (k : Ix3 → ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hN : ContDiffAt ℝ (1+1) N x)
    (hL : ContDiffAt ℝ (1+1) L x)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (pairB : ∀ i : Ix3, ∀ᶠ y in 𝓝 x,
      chartB G (j y) (normCutPullNabla G j N y w) (fderiv ℝ j y (z i)) = fderiv ℝ L y (z i))
    (pairC : ∀ i : Ix3, chartB G (j x) (normCutPullNabla G j N x w)
      (fderiv ℝ j x (C i)) = fderiv ℝ L x (C i))
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (hSplit : ∀ i, immersionSecond G j x (z i) (z i) =
      (fderiv ℝ j x) (C i) + k i • N x)
    (e : Ix4 → SpaceTimeModel) (hN0 : e 0 = N x)
    (hTan : ∀ i : Ix3, e i.succ = (fderiv ℝ j x) (z i))
    (orth : ∀ a b, chartB G (j x) (e a) (e b) = normDFrame a b) :
    (∑ i : Ix3, fderiv ℝ (graphFamilySecondForm G j N (z i) (z i)) x w) =
      (∑ i : Ix3, graphFamilyNormalHessian L x (z i) (z i) (C i)) -
        L x * normActualHamiltonianRicci G (j x) e 0 0 +
        L x * ∑ i : Ix3, chartB G (j x) (normCutPullNabla G j N x (z i))
          (normCutPullNabla G j N x (z i)) := by
  have hJ : (fderiv ℝ j x) w = L x • N x := hNormFlow.eq_of_nhds
  let Ccurv : Ix3 → ℝ := fun i =>
    chartB G (j x) (normChartCurvature G (j x) (e 0) (e i.succ) (e 0)) (e i.succ)
  let Shield : Ix3 → ℝ := fun i =>
    chartB G (j x) (normCutPullNabla G j N x (z i)) (normCutPullNabla G j N x (z i))
  let H : Ix3 → ℝ := fun i => graphFamilyNormalHessian L x (z i) (z i) (C i)
  have hs (i : Ix3) :
      fderiv ℝ (graphFamilySecondForm G j N (z i) (z i)) x w =
        H i + L x*Ccurv i + L x*Shield i := by
    have h := graphFamilyNormalHessian_actual_spatial_second G j N L x w (z i) (z i) (C i) (k i)
      M hj hN hL hUnit (pairB i) (pairC i) hNormFlow (hSplit i)
    dsimp only at h
    rw [hJ,←hN0,←hTan i,graphNormalCurvature_linear_first] at h
    simpa only [Ccurv,Shield,H,map_smul,smul_apply,smul_eq_mul] using h
  have hC : ∑ i : Ix3, Ccurv i = -normActualHamiltonianRicci G (j x) e 0 0 :=
    graphNormalCurvature_trace_actualRicci G (j x) M near e orth
  calc
    _ = ∑ i : Ix3, (H i + L x*Ccurv i + L x*Shield i) :=
      Finset.sum_congr rfl (fun i _ => hs i)
    _ = (∑ i, H i) + L x*(∑ i, Ccurv i) + L x*(∑ i, Shield i) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      rw [hC]
      change (∑ i,H i) + L x * -normActualHamiltonianRicci G (j x) e 0 0 +
        L x*(∑ i,Shield i) = (∑ i,H i)-L x*normActualHamiltonianRicci G (j x) e 0 0 +
          L x*(∑ i,Shield i)
      ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNormalCurvature_trace_actualRicci
#print axioms EMClassification.Tod4.graphFamilyNormalJacobi_trace_of_actual_frame
